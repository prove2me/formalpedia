-- Prove2me | solution 1 for PGLandscape.Regularized.barrier_greedy_kl_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T19:22:03.105061+00:00
-- url     : https://prove2.me/submissions/21242532-9420-4276-845d-e916ac186603

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_de.hex_fc.Def_FoundationsML_ReinforcementLearning_PolicyValue
import Definitions.hex_83.hex_b8.Def_FoundationsML_ReinforcementLearning_QFunction
import Definitions.hex_18.hex_69.Def_PGLandscape_Regularized_Model
set_option autoImplicit false
open FoundationsML.ReinforcementLearning
open scoped ENNReal
namespace PGLandscape.Regularized

noncomputable def Kf {I : Type*} [Fintype I] (a : I → ℝ) : ℝ :=
  ∑ i, (1 / (Fintype.card I : ℝ)) * Real.log ((1 / (Fintype.card I : ℝ)) / a i)

lemma Kf_nonneg {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (h1 : ∑ i, a i = 1) : 0 ≤ Kf a := by
  have hk : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  unfold Kf
  have : ∀ i ∈ Finset.univ, (1 / (Fintype.card I : ℝ)) - a i ≤
      (1 / (Fintype.card I : ℝ)) * Real.log ((1 / (Fintype.card I : ℝ)) / a i) := by
    intro i _
    have hx : 0 < (1 / (Fintype.card I : ℝ)) / a i := div_pos (by positivity) (ha i)
    have h := Real.one_sub_inv_le_log_of_pos hx
    have e : ((1 / (Fintype.card I : ℝ)) / a i)⁻¹ = (Fintype.card I : ℝ) * a i := by
      field_simp
    rw [e] at h
    have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1 / (Fintype.card I : ℝ))
    calc (1 / (Fintype.card I : ℝ)) - a i = (1 / (Fintype.card I : ℝ)) * (1 - (Fintype.card I : ℝ) * a i) := by
          field_simp
      _ ≤ _ := this
  refine le_trans ?_ (Finset.sum_le_sum this)
  rw [Finset.sum_sub_distrib, h1]
  simp

lemma klU_eq {I : Type*} [Fintype I] (a : I → ℝ) (ha : ∀ i, 0 < a i) :
    klUniform a = ENNReal.ofReal (Kf a) := by
  unfold klUniform Kf
  rw [if_pos ha]

lemma real_ineq {I : Type*} [Fintype I] [Nonempty I] (Q : I → ℝ) (hQ : ∀ i, 0 ≤ Q i) (lam : ℝ)
    (hlam : 0 < lam) (p : I → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hmin : ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
      ENNReal.ofReal (∑ i, Q i * p i) + ENNReal.ofReal lam * klUniform p ≤
      ENNReal.ofReal (∑ i, Q i * a i) + ENNReal.ofReal lam * klUniform a)
    (a : I → ℝ) (ha0 : ∀ i, 0 < a i) (ha1 : ∑ i, a i = 1) :
    ∑ i, Q i * p i + lam * Kf p ≤ ∑ i, Q i * a i + lam * Kf a := by
  have h := hmin a (fun i => (ha0 i).le) ha1
  rw [klU_eq p hp0, klU_eq a ha0] at h
  have hKp := Kf_nonneg p hp0 hp1
  have hKa := Kf_nonneg a ha0 ha1
  have hxp : 0 ≤ ∑ i, Q i * p i := Finset.sum_nonneg (fun i _ => mul_nonneg (hQ i) (hp0 i).le)
  have hxa : 0 ≤ ∑ i, Q i * a i := Finset.sum_nonneg (fun i _ => mul_nonneg (hQ i) (ha0 i).le)
  rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul hlam.le,
    ← ENNReal.ofReal_add hxp (by positivity), ← ENNReal.ofReal_add hxa (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

lemma pos_of_min {I : Type*} [Fintype I] [Nonempty I] (Q : I → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (p : I → ℝ)
    (hmin : ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
      ENNReal.ofReal (∑ i, Q i * p i) + ENNReal.ofReal lam * klUniform p ≤
      ENNReal.ofReal (∑ i, Q i * a i) + ENNReal.ofReal lam * klUniform a) :
    ∀ i, 0 < p i := by
  by_contra hcon
  have hk : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hnp : ¬ ∀ i, 0 < p i := hcon
  have hp : klUniform p = ⊤ := by unfold klUniform; rw [if_neg hnp]
  have hu : ∀ i : I, 0 < (fun _ : I => 1 / (Fintype.card I : ℝ)) i := fun i => by
    show 0 < 1 / (Fintype.card I : ℝ); positivity
  have hu1 : ∑ _i : I, (1 / (Fintype.card I : ℝ)) = 1 := by
    simp
  have h := hmin (fun _ => 1 / (Fintype.card I : ℝ)) (fun i => (hu i).le) hu1
  rw [klU_eq _ hu, hp, ENNReal.mul_top (by simpa using hlam), add_top] at h
  have : ENNReal.ofReal (∑ i, Q i * (1 / (Fintype.card I : ℝ))) +
      ENNReal.ofReal lam * ENNReal.ofReal (Kf (fun _ : I => 1 / (Fintype.card I : ℝ))) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  exact this (top_le_iff.1 h)

lemma foc {I : Type*} [Fintype I] [Nonempty I] (Q : I → ℝ) (hQ : ∀ i, 0 ≤ Q i) (lam : ℝ)
    (hlam : 0 < lam) (p : I → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hmin : ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
      ENNReal.ofReal (∑ i, Q i * p i) + ENNReal.ofReal lam * klUniform p ≤
      ENNReal.ofReal (∑ i, Q i * a i) + ENNReal.ofReal lam * klUniform a)
    (i j : I) (hij : i ≠ j) :
    Q i - Q j = lam / (Fintype.card I : ℝ) * (1 / p i - 1 / p j) := by
  classical
  have hk : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  set c : I → ℝ := fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0) with hc
  set a : ℝ → I → ℝ := fun t l => p l + t * c l with ha
  set g : ℝ → ℝ := fun t => ∑ l, Q l * (p l + t * c l) +
    lam * ∑ l, (1 / (Fintype.card I : ℝ)) * (Real.log (1 / (Fintype.card I : ℝ)) - Real.log (p l + t * c l)) with hg
  set δ : ℝ := min (p i) (p j) with hδ
  have hδ0 : 0 < δ := lt_min (hp0 i) (hp0 j)
  have hapos : ∀ t, |t| < δ → ∀ l, 0 < a t l := by
    intro t ht l
    have h1 : -t < p i := lt_of_lt_of_le (lt_of_le_of_lt (neg_le_abs t) ht) (min_le_left _ _)
    have h2 : t < p j := lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self t) ht) (min_le_right _ _)
    simp only [ha, hc]
    by_cases hli : l = i
    · subst hli; simp [hij]; linarith
    · by_cases hlj : l = j
      · subst hlj; simp [hli]; linarith
      · simp [hli, hlj]; exact hp0 l
  have hasum : ∀ t, ∑ l, a t l = 1 := by
    intro t
    simp only [ha, hc, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hp1]
    ring
  have hgeq : ∀ t, |t| < δ → g t = ∑ l, Q l * a t l + lam * Kf (a t) := by
    intro t ht
    simp only [hg, Kf, ha]
    congr 2
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have := hapos t ht l
    simp only [ha] at this
    rw [Real.log_div (by positivity) this.ne']
  have hmin' : IsLocalMin g 0 := by
    have hball : Metric.ball (0:ℝ) δ ∈ nhds (0:ℝ) := Metric.ball_mem_nhds 0 hδ0
    filter_upwards [hball] with t ht
    have ht' : |t| < δ := by simpa [Real.dist_eq] using ht
    have h0 : |(0:ℝ)| < δ := by simpa using hδ0
    rw [hgeq t ht', hgeq 0 h0]
    have := real_ineq Q hQ lam hlam p hp0 hp1 hmin (a t) (hapos t ht') (hasum t)
    have e0 : a 0 = p := by funext l; simp [ha]
    rw [e0]
    exact this
  have hd : HasDerivAt g (∑ l, Q l * c l + lam * ∑ l, (1 / (Fintype.card I : ℝ)) * (0 - c l / (p l + 0 * c l))) 0 := by
    have hl : ∀ l ∈ Finset.univ, HasDerivAt (fun t : ℝ => Q l * (p l + t * c l)) (Q l * c l) 0 := by
      intro l _
      have : HasDerivAt (fun t : ℝ => p l + t * c l) (c l) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (c l)).const_add (p l)
      simpa using this.const_mul (Q l)
    have hl2 : ∀ l ∈ Finset.univ, HasDerivAt (fun t : ℝ => (1 / (Fintype.card I : ℝ)) * (Real.log (1 / (Fintype.card I : ℝ)) - Real.log (p l + t * c l))) ((1 / (Fintype.card I : ℝ)) * (0 - c l / (p l + 0 * c l))) 0 := by
      intro l _
      have h1 : HasDerivAt (fun t : ℝ => p l + t * c l) (c l) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (c l)).const_add (p l)
      have h2 := h1.log (by simpa using (hp0 l).ne')
      have h3 := (h2.const_sub (Real.log (1 / (Fintype.card I : ℝ)))).const_mul (1 / (Fintype.card I : ℝ))
      simpa using h3
    have e1 := HasDerivAt.fun_sum hl
    have e2 := HasDerivAt.fun_sum hl2
    exact e1.add (e2.const_mul lam)
  have h0 := hmin'.hasDerivAt_eq_zero hd
  simp only [hc, zero_mul, add_zero, zero_sub, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_div, ite_div, zero_div, mul_neg, Finset.sum_neg_distrib] at h0
  have hji : j ≠ i := hij.symm
  simp only [hij, hji, if_false, add_zero, neg_zero, sub_zero] at h0
  field_simp at h0 ⊢
  linarith
lemma kl_core {I : Type*} [Fintype I] [Nonempty I] (Q : I → ℝ) (hQ : ∀ i, 0 ≤ Q i) (C : ℝ)
    (hC : ∀ i, Q i ≤ C) (lam : ℝ) (hlam : 0 < lam) (p : I → ℝ) (hp1 : ∑ i, p i = 1)
    (hmin : ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
      ENNReal.ofReal (∑ i, Q i * p i) + ENNReal.ofReal lam * klUniform p ≤
      ENNReal.ofReal (∑ i, Q i * a i) + ENNReal.ofReal lam * klUniform a) :
    ENNReal.ofReal lam * klUniform p ≤ ENNReal.ofReal (lam * Real.log (1 + C / lam)) := by
  have hk : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hp0 := pos_of_min Q lam hlam p hmin
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have hge : 1 ≤ (Fintype.card I : ℝ) * p i0 := by
    calc (1:ℝ) = ∑ i, p i := hp1.symm
      _ ≤ ∑ _i : I, p i0 := Finset.sum_le_sum (fun i _ => hi0 i (Finset.mem_univ i))
      _ = _ := by simp
  have hw0 : lam / ((Fintype.card I : ℝ) * p i0) ≤ lam := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hw : ∀ l, lam / ((Fintype.card I : ℝ) * p l) ≤ lam + C := by
    intro l
    by_cases hl : l = i0
    · subst hl
      have : (0:ℝ) ≤ C := le_trans (hQ l) (hC l)
      linarith
    · have := foc Q hQ lam hlam p hp0 hp1 hmin l i0 hl
      have e : lam / (Fintype.card I : ℝ) * (1 / p l - 1 / p i0) =
          lam / ((Fintype.card I : ℝ) * p l) - lam / ((Fintype.card I : ℝ) * p i0) := by
        have := (hp0 l).ne'; have := (hp0 i0).ne'; field_simp
      rw [e] at this
      linarith [hQ l, hC i0, hQ i0, hC l]
  have hKf : Kf p ≤ Real.log (1 + C / lam) := by
    unfold Kf
    have : ∀ l ∈ Finset.univ, (1 / (Fintype.card I : ℝ)) * Real.log ((1 / (Fintype.card I : ℝ)) / p l)
        ≤ (1 / (Fintype.card I : ℝ)) * Real.log (1 + C / lam) := by
      intro l _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hx : 0 < (1 / (Fintype.card I : ℝ)) / p l := div_pos (by positivity) (hp0 l)
      refine Real.log_le_log hx ?_
      have h := hw l
      have e : lam / ((Fintype.card I : ℝ) * p l) = lam * ((1 / (Fintype.card I : ℝ)) / p l) := by
        have := (hp0 l).ne'; field_simp
      rw [e] at h
      rw [show 1 + C / lam = (lam + C) / lam by field_simp, le_div_iff₀ hlam]
      linarith
    refine le_trans (Finset.sum_le_sum this) ?_
    simp
  rw [klU_eq p hp0, ← ENNReal.ofReal_mul hlam.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKf hlam.le)

lemma occ_prop {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (π : S → I → ℝ) (hπ : IsPolicy π) (hP : IsTransitionKernel P)
    (s0 : S) (t : ℕ) :
    (∀ s, 0 ≤ OccupationDist π P s0 t s) ∧ ∑ s, OccupationDist π P s0 t s = 1 := by
  have hIT : ∀ s s', 0 ≤ InducedTransition π P s s' := fun s s' =>
    Finset.sum_nonneg (fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 s'))
  have hITs : ∀ s, ∑ s', InducedTransition π P s s' = 1 := by
    intro s
    unfold InducedTransition
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hP s _).2, mul_one]
    exact (hπ s).2
  induction t with
  | zero =>
    refine ⟨fun s => by simp only [OccupationDist]; split_ifs <;> norm_num, ?_⟩
    simp [OccupationDist]
  | succ t ih =>
    refine ⟨fun s' => ?_, ?_⟩
    · simp only [OccupationDist]
      exact Finset.sum_nonneg (fun s _ => mul_nonneg (ih.1 s) (hIT s s'))
    · simp only [OccupationDist]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hITs, mul_one]
      exact ih.2

lemma occ_le_one {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (π : S → I → ℝ) (hπ : IsPolicy π) (hP : IsTransitionKernel P)
    (s0 : S) (t : ℕ) (s : S) : OccupationDist π P s0 t s ≤ 1 := by
  have h := occ_prop P π hπ hP s0 t
  rw [← h.2]
  exact Finset.single_le_sum (f := fun s => OccupationDist π P s0 t s) (fun s _ => h.1 s)
    (Finset.mem_univ s)


lemma V_bounds {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hP : IsTransitionKernel P) (hg0 : ∀ s i, 0 ≤ gs s i) (M : ℝ) (hM : ∀ s i, gs s i ≤ M)
    (π : S → I → ℝ) (hπ : IsPolicy π) (s : S) :
    0 ≤ PolicyValue π P gs γ s ∧ PolicyValue π P gs γ s ≤ M / (1 - γ) := by
  have hR0 : ∀ s', 0 ≤ InducedReward π gs s' ∧ InducedReward π gs s' ≤ M := by
    intro s'
    unfold InducedReward
    refine ⟨Finset.sum_nonneg (fun a _ => mul_nonneg ((hπ s').1 a) (hg0 s' a)), ?_⟩
    calc ∑ a, π s' a * gs s' a ≤ ∑ a, π s' a * M :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hM s' a) ((hπ s').1 a))
      _ = M := by rw [← Finset.sum_mul, (hπ s').2, one_mul]
  have hterm0 : ∀ t : ℕ, 0 ≤ γ ^ t * ∑ s', OccupationDist π P s t s' * InducedReward π gs s' := fun t =>
    mul_nonneg (pow_nonneg hγ0.le t) (Finset.sum_nonneg (fun s' _ =>
      mul_nonneg ((occ_prop P π hπ hP s t).1 s') (hR0 s').1))
  have hM0 : 0 ≤ M := le_trans (hR0 s).1 (hR0 s).2
  have hterm1 : ∀ t : ℕ, γ ^ t * ∑ s', OccupationDist π P s t s' * InducedReward π gs s' ≤ γ ^ t * M := by
    intro t
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0.le t)
    calc ∑ s', OccupationDist π P s t s' * InducedReward π gs s' ≤ ∑ s', OccupationDist π P s t s' * M :=
          Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hR0 s').2 ((occ_prop P π hπ hP s t).1 s'))
      _ = M := by rw [← Finset.sum_mul, (occ_prop P π hπ hP s t).2, one_mul]
  have hsg : Summable (fun t : ℕ => γ ^ t * M) := (summable_geometric_of_lt_one hγ0.le hγ1).mul_right M
  have hsf : Summable (fun t : ℕ => γ ^ t * ∑ s', OccupationDist π P s t s' * InducedReward π gs s') :=
    Summable.of_nonneg_of_le hterm0 hterm1 hsg
  unfold PolicyValue
  refine ⟨tsum_nonneg hterm0, ?_⟩
  calc _ ≤ ∑' t : ℕ, γ ^ t * M := Summable.tsum_le_tsum hterm1 hsf hsg
    _ = M / (1 - γ) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0.le hγ1]; field_simp

lemma Q_bounds {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hP : IsTransitionKernel P) (hg0 : ∀ s i, 0 ≤ gs s i) (M : ℝ) (hM : ∀ s i, gs s i ≤ M)
    (π : S → I → ℝ) (hπ : IsPolicy π) (s : S) (i : I) :
    0 ≤ QFunction π P gs γ s i ∧ QFunction π P gs γ s i ≤ M / (1 - γ) := by
  have hV := V_bounds P gs γ hγ0 hγ1 hP hg0 M hM π hπ
  have h1 : 0 < 1 - γ := by linarith
  unfold QFunction
  refine ⟨add_nonneg (hg0 s i) (mul_nonneg hγ0.le (Finset.sum_nonneg (fun s' _ =>
      mul_nonneg ((hP s i).1 s') (hV s').1))), ?_⟩
  have : ∑ s', P s i s' * PolicyValue π P gs γ s' ≤ M / (1 - γ) := by
    calc _ ≤ ∑ s', P s i s' * (M / (1 - γ)) :=
          Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hV s').2 ((hP s i).1 s'))
      _ = M / (1 - γ) := by rw [← Finset.sum_mul, (hP s i).2, one_mul]
  have e : M / (1 - γ) = M + γ * (M / (1 - γ)) := by field_simp; ring
  calc gs s i + γ * ∑ s', P s i s' * PolicyValue π P gs γ s' ≤ M + γ * (M / (1 - γ)) :=
        add_le_add (hM s i) (mul_le_mul_of_nonneg_left this hγ0.le)
    _ = _ := e.symm

theorem main {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    [Nonempty S] [Nonempty I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (ρ : S → ℝ) (lam : ℝ)
    (hM : IsRegMDP P gs γ ρ) (hlam : 0 < lam)
    (π₀ : S → I → ℝ) (hπ₀ : IsCostOptimal P gs γ π₀)
    (πlam' : S → I → ℝ) (hgreedy : IsBarrierGreedy P gs γ lam π₀ πlam') :
    ∀ s : S, ENNReal.ofReal lam * klUniform (πlam' s) ≤
      ENNReal.ofReal (lam * Real.log (1 + costConst gs γ / lam)) := by
  intro s
  obtain ⟨hP, hg0, hγ0, hγ1, -, -⟩ := hM
  set M' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × I => |gs p.1 p.2|) with hM'
  have hle : ∀ s i, gs s i ≤ M' := fun s i =>
    le_trans (le_abs_self _) (Finset.le_sup' (fun p : S × I => |gs p.1 p.2|) (Finset.mem_univ (s, i)))
  have hM'0 : 0 ≤ M' := le_trans (hg0 s (Classical.arbitrary I)) (hle s _)
  have h1 : 0 < 1 - γ := by linarith
  have hB := Q_bounds P gs γ hγ0 hγ1 hP hg0 M' hle π₀ hπ₀.1 s
  have hc : M' / (1 - γ) ≤ costConst gs γ := by
    unfold costConst
    rw [← hM']
    have : 0 ≤ M' / (1 - γ) := by positivity
    have e : 2 * M' / (1 - γ) = 2 * (M' / (1 - γ)) := by ring
    rw [e]; linarith
  exact kl_core (fun i => QFunction π₀ P gs γ s i) (fun i => (hB i).1) (costConst gs γ)
    (fun i => le_trans (hB i).2 hc) lam hlam (πlam' s) (hgreedy.1 s).2 (hgreedy.2 s)

end PGLandscape.Regularized

theorem solution {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    [Nonempty S] [Nonempty I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (ρ : S → ℝ) (lam : ℝ)
    (hM : PGLandscape.Regularized.IsRegMDP P gs γ ρ) (hlam : 0 < lam)
    (π₀ : S → I → ℝ) (hπ₀ : PGLandscape.Regularized.IsCostOptimal P gs γ π₀)
    (πlam' : S → I → ℝ) (hgreedy : PGLandscape.Regularized.IsBarrierGreedy P gs γ lam π₀ πlam') :
    ∀ s : S, ENNReal.ofReal lam * PGLandscape.Regularized.klUniform (πlam' s) ≤
      ENNReal.ofReal (lam * Real.log (1 + PGLandscape.Regularized.costConst gs γ / lam)) :=
  PGLandscape.Regularized.main P gs γ ρ lam hM hlam π₀ hπ₀ πlam' hgreedy
