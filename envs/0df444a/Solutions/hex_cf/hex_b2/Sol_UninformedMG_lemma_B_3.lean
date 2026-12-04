-- Prove2me | solution 1 for UninformedMG.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:50:01.710348+00:00
-- url     : https://prove2.me/submissions/c4c30086-b7f3-4c40-a8d3-2d2d5cca72eb

import Mathlib
import Definitions.hex_d2.hex_d7.Def_UninformedMG_grid
import Definitions.hex_9b.hex_7b.Def_UninformedMG_Run
import Definitions.hex_d8.hex_56.Def_UninformedMG_Phi
import Definitions.hex_08.hex_ae.Def_UninformedMG_divRes
import Definitions.hex_cb.hex_09.Def_UninformedMG_potQ
import Theorems.hex_1f.hex_6b.Thm_UninformedMG_lemma_B_1
import Theorems.hex_02.hex_41.Thm_UninformedMG_lemma_B_2
import Theorems.hex_b8.hex_30.Thm_UninformedMG_lemma_B_6
import Theorems.hex_35.hex_43.Thm_UninformedMG_visit_residual_identity
import Theorems.hex_af.hex_52.Thm_UninformedMG_divergence_uniform_start

section
namespace UninformedMG

namespace Dev.Common

open MeasureTheory

variable {H : ℕ} {G : Game H} {V : CandClass G} {K : ℕ} {lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {I : Interaction G K Ω P}

lemma run_joint (R : Run V lam I) (j : Fin (K + 1)) (ω : Ω) : IsJoint V (R.w j ω) (R.pi j ω) := by
  induction j using Fin.cases with
  | zero =>
    rw [R.init_w, R.init_pi]
    have h1 : (0:ℝ) < Fintype.card V.C := by exact_mod_cast Fintype.card_pos
    refine ⟨⟨fun _ => by unfold unifW; positivity, ?_⟩, fun h s v => ⟨fun _ => by
      unfold unifPi; positivity, ?_⟩⟩
    · unfold unifW
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self h1.ne']
    · have h2 : (0:ℝ) < Fintype.card (G.Act h) := by exact_mod_cast Fintype.card_pos
      unfold unifPi
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self h2.ne']
  | succ k => exact R.update_joint k ω

end Dev.Common

end UninformedMG
end

section
namespace UninformedMG

namespace Dev.Prob

open MeasureTheory

section General

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Evaluating a measurable family at a measurable finite-valued index. -/
lemma meas_sel {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (X : Ω → ι) (hX : Measurable X) (f : ι → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) : Measurable (fun ω => f (X ω) ω) := by
  have e : (fun ω => f (X ω) ω) = fun ω => ∑ i, if X ω = i then f i ω else 0 := by
    funext ω
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [e]
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact Measurable.ite (hX (measurableSet_singleton i)) (hf i) measurable_const

lemma integrable_bdd {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs]; exact h ω))

/-- A product of nonnegative variables with conditional expectation at most one. -/
lemma condExp_prod_le_one {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ m0)
    (X : ℕ → Ω → ℝ) (C : ℝ) (n : ℕ)
    (hX : ∀ t < n, Measurable[ℱ (t + 1)] (X t))
    (h0 : ∀ t < n, ∀ ω, 0 ≤ X t ω) (h1 : ∀ t < n, ∀ ω, X t ω ≤ C)
    (hE : ∀ t < n, P[X t | ℱ t] ≤ᵐ[P] fun _ => 1) :
    P[fun ω => ∏ t ∈ Finset.range n, X t ω | ℱ 0] ≤ᵐ[P] fun _ => 1 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [condExp_const (hle 0)]
  | succ n ih =>
    have IH := ih (fun t ht => hX t (by omega)) (fun t ht => h0 t (by omega))
      (fun t ht => h1 t (by omega)) (fun t ht => hE t (by omega))
    set Q : Ω → ℝ := fun ω => ∏ t ∈ Finset.range n, X t ω with hQ
    have hQm : Measurable[ℱ n] Q := by
      refine Finset.measurable_prod _ (fun t ht => ?_)
      rw [Finset.mem_range] at ht
      exact (hX t (by omega)).mono (hmono (by omega)) le_rfl
    have hQm0 : Measurable Q := hQm.mono (hle n) le_rfl
    have hXm0 : Measurable (X n) := (hX n (by omega)).mono (hle _) le_rfl
    have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => Finset.prod_nonneg (fun t ht => by
      rw [Finset.mem_range] at ht
      exact h0 t (by omega) ω)
    have hQC : ∀ ω, Q ω ≤ C ^ n := by
      intro ω
      have : ∏ t ∈ Finset.range n, X t ω ≤ ∏ _t ∈ Finset.range n, C :=
        Finset.prod_le_prod (fun t ht => by
          rw [Finset.mem_range] at ht
          exact h0 t (by omega) ω) (fun t ht => by
          rw [Finset.mem_range] at ht
          exact h1 t (by omega) ω)
      simpa using this
    have hQi : Integrable Q P := integrable_bdd hQm0 (C ^ n) (fun ω => by
      rw [abs_of_nonneg (hQ0 ω)]; exact hQC ω)
    have hXi : Integrable (X n) P := integrable_bdd hXm0 C (fun ω => by
      rw [abs_of_nonneg (h0 n (by omega) ω)]; exact h1 n (by omega) ω)
    have hQXi : Integrable (fun ω => Q ω * X n ω) P := by
      refine integrable_bdd (hQm0.mul hXm0) (C ^ n * C) (fun ω => ?_)
      rw [abs_of_nonneg (mul_nonneg (hQ0 ω) (h0 n (by omega) ω))]
      exact mul_le_mul (hQC ω) (h1 n (by omega) ω) (h0 n (by omega) ω)
        (le_trans (hQ0 ω) (hQC ω))
    have e : (fun ω => ∏ t ∈ Finset.range (n + 1), X t ω) = fun ω => Q ω * X n ω := by
      funext ω
      rw [Finset.prod_range_succ]
    rw [e]
    have h2 : P[fun ω => Q ω * X n ω | ℱ n] ≤ᵐ[P] Q := by
      have h3 : P[Q * X n | ℱ n] =ᵐ[P] Q * P[X n | ℱ n] :=
        condExp_mul_of_stronglyMeasurable_left hQm.stronglyMeasurable hQXi hXi
      refine h3.le.trans ?_
      filter_upwards [hE n (by omega)] with ω hω
      simp only [Pi.mul_apply]
      exact mul_le_of_le_one_right (hQ0 ω) hω
    have h4 := condExp_condExp_of_le (μ := P) (f := fun ω => Q ω * X n ω)
      (hmono (Nat.zero_le n)) (hle n)
    refine h4.symm.le.trans ?_
    exact (condExp_mono integrable_condExp hQi h2).trans IH

end General

section Step

variable {H K : ℕ} {G : Game H} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (I : Interaction G K Ω P)

lemma filt_mono {k k' : Fin K} {h h' : Fin (H + 1)} (hh : k < k' ∨ k = k' ∧ h ≤ h') :
    I.filt (toLex (k, h)) ≤ I.filt (toLex (k', h')) := by
  apply I.filt.mono
  rw [Prod.Lex.toLex_le_toLex]
  exact hh

lemma meas_lpol (k : Fin K) (h : Fin H) (s : G.St h.castSucc) (a : G.Act h) :
    Measurable[I.filt (toLex (k, 0))] (fun ω => I.lpol k ω h s a) :=
  (measurable_pi_apply a).comp ((measurable_pi_apply s).comp
    ((measurable_pi_apply h).comp (I.lpol_meas k)))

lemma meas_opol (k : Fin K) (h : Fin H) (s : G.St h.castSucc) (b : G.Opp h) :
    Measurable[I.filt (toLex (k, 0))] (fun ω => I.opol k ω h s b) :=
  (measurable_pi_apply b).comp ((measurable_pi_apply s).comp
    ((measurable_pi_apply h).comp (I.opol_meas k)))

end Step

end Dev.Prob

end UninformedMG
end

section
namespace UninformedMG

namespace Dev.Kern

variable {H : ℕ} {G : Game H} {V : CandClass G}

lemma visit_zero (π : CPolicy V) (q : Mixing V) (T : Kernel G) (s₁ s : G.St 0) :
    visit V π q T s₁ 0 s = if s = s₁ then 1 else 0 := rfl

lemma visit_succ (π : CPolicy V) (q : Mixing V) (T : Kernel G) (s₁ : G.St 0) (i : Fin H)
    (s' : G.St i.succ) : visit V π q T s₁ i.succ s' =
      ∑ s, ∑ v, ∑ a, visit V π q T s₁ i.castSucc s * q i s v * π i s v a * T i s a s' := rfl

lemma visit_cont {X : Type*} [TopologicalSpace X] (π : CPolicy V) (q : X → Mixing V)
    (T : X → Kernel G) (s₁ : G.St 0) (hq : Continuous q) (hT : Continuous T)
    (h : Fin (H + 1)) (s : G.St h) : Continuous (fun x => visit V π (q x) (T x) s₁ h s) := by
  induction h using Fin.induction with
  | zero =>
    simp only [visit_zero]
    exact continuous_const
  | succ i ih =>
    simp only [visit_succ]
    refine continuous_finsetSum _ (fun s _ => continuous_finsetSum _ (fun v _ =>
      continuous_finsetSum _ (fun a _ => ?_)))
    have := ih s
    exact ((this.mul (by fun_prop)).mul continuous_const).mul (by fun_prop)

lemma drift_cont {X : Type*} [TopologicalSpace X] (π : CPolicy V) (q : X → Mixing V)
    (T : X → Kernel G) (s₁ : G.St 0) (hq : Continuous q) (hT : Continuous T) :
    Continuous (fun x => drift V π (q x) (T x) s₁) := by
  unfold drift
  refine continuous_finsetSum _ (fun h _ => continuous_finsetSum _ (fun s _ =>
    continuous_finsetSum _ (fun v _ => continuous_finsetSum _ (fun a _ => ?_))))
  have := visit_cont π q T s₁ hq hT h.castSucc s
  exact ((this.mul (by fun_prop)).mul continuous_const).mul (by fun_prop)

lemma kernel_compact : IsCompact {T : Kernel G | IsKernel G T} := by
  have e : {T : Kernel G | IsKernel G T} =
      Set.univ.pi (fun h => Set.univ.pi (fun s => Set.univ.pi
        (fun (_ : G.Act h) => stdSimplex ℝ (G.St h.succ)))) := by
    ext T
    simp [IsKernel, Set.mem_pi]
  rw [e]
  exact isCompact_univ_pi (fun h => isCompact_univ_pi (fun s => isCompact_univ_pi
    (fun a => isCompact_stdSimplex ℝ _)))

instance kernel_nonempty : Nonempty {T : Kernel G // IsKernel G T} :=
  ⟨⟨fun h _ _ _ => 1 / (Fintype.card (G.St h.succ) : ℝ), fun h s a => ⟨fun _ => by positivity, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self]
    exact_mod_cast Fintype.card_ne_zero⟩⟩⟩

lemma obj_bdd (lam : ℝ) (w : V.C → ℝ) (π : CPolicy V) (q : Mixing V) (s₁ : G.St 0) :
    BddAbove (Set.range (fun T : {T : Kernel G // IsKernel G T} =>
      drift V π q T.1 s₁ + lam * Jcost V w π q T.1 s₁)) := by
  have hc : Continuous (fun T : Kernel G => drift V π q T s₁ + lam * Jcost V w π q T s₁) := by
    refine (drift_cont π (fun _ => q) (fun T => T) s₁ continuous_const continuous_id).add
      (continuous_const.mul ?_)
    unfold Jcost
    refine continuous_finsetSum _ (fun h _ => continuous_finsetSum _ (fun s _ => ?_))
    exact (visit_cont π (fun _ => q) (fun T => T) s₁ continuous_const continuous_id _ _).mul
      continuous_const
  obtain ⟨b, hb⟩ := (kernel_compact (G := G)).bddAbove_image hc.continuousOn
  refine ⟨b, ?_⟩
  rintro x ⟨T, rfl⟩
  exact hb ⟨T.1, T.2, rfl⟩

end Dev.Kern

end UninformedMG
end

section
namespace UninformedMG

namespace Dev.KL

open GraphAlignment.Impossible

lemma term_nonneg {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    0 ≤ p * Real.log (p / r) - p + r ∧ (p * Real.log (p / r) - p + r = 0 → p = r) := by
  rcases hp.eq_or_lt with h | h
  · subst h
    simp only [zero_mul, sub_zero, zero_add]
    exact ⟨hr.le, fun h => absurd h hr.ne'⟩
  · have hx : 0 < r / p := div_pos hr h
    have e : Real.log (p / r) = - Real.log (r / p) := by
      rw [← Real.log_inv, inv_div]
    have e2 : p * (r / p) = r := by field_simp
    constructor
    · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) h.le
      rw [e]
      linarith
    · intro hz
      by_contra hne
      have hx1 : r / p ≠ 1 := by
        intro h1
        rw [div_eq_one_iff_eq h.ne'] at h1
        exact hne h1.symm
      have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hx hx1) h
      rw [e] at hz
      linarith

lemma kl_nonneg' {ι : Type} [Fintype ι] (p r : ι → ℝ) (hp : p ∈ stdSimplex ℝ ι)
    (hr : r ∈ stdSimplex ℝ ι) (hr0 : ∀ i, 0 < r i) :
    0 ≤ kl p r ∧ (kl p r ≤ 0 → p = r) := by
  have e : kl p r = ∑ i, (p i * Real.log (p i / r i) - p i + r i) := by
    unfold kl
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hr.2]
    ring
  have hn : ∀ i ∈ Finset.univ, 0 ≤ p i * Real.log (p i / r i) - p i + r i :=
    fun i _ => (term_nonneg (hp.1 i) (hr0 i)).1
  refine ⟨e ▸ Finset.sum_nonneg hn, fun h => ?_⟩
  have h0 : ∑ i, (p i * Real.log (p i / r i) - p i + r i) = 0 :=
    le_antisymm (e ▸ h) (Finset.sum_nonneg hn)
  funext i
  exact (term_nonneg (hp.1 i) (hr0 i)).2
    ((Finset.sum_eq_zero_iff_of_nonneg hn).1 h0 i (Finset.mem_univ _))

variable {H : ℕ} {G : Game H} {V : CandClass G}

lemma divRes_nonneg (u : V.C → ℝ) (ρ : CPolicy V) (hz : IsJoint V u ρ)
    (w : V.C → ℝ) (π : CPolicy V) (hw : IsJoint V w π) (hw0 : ∀ v, 0 < w v)
    (hπ0 : ∀ h s v a, 0 < π h s v a) : 0 ≤ divRes V u ρ w π := by
  unfold divRes
  refine add_nonneg (mul_nonneg (by positivity) (kl_nonneg' u w hz.1 hw.1 hw0).1) ?_
  refine Finset.sum_nonneg (fun h _ => Finset.sum_nonneg (fun s _ => Finset.sum_nonneg
    (fun v _ => mul_nonneg (hz.1.1 v) ?_)))
  exact (kl_nonneg' _ _ (hz.2 h s v) (hw.2 h s v) (fun a => hπ0 h s v a)).1

end Dev.KL

end UninformedMG
end

section
namespace UninformedMG

namespace Dev.B3

open MeasureTheory Dev.Prob

variable {H K : ℕ} {G : Game H} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma grid_bounds (hH : 0 < H) (hK : 0 < K) (n : GridPt G K) (h : Fin (H + 1)) (s : G.St h) :
    0 ≤ gridVal G K n h s ∧ gridVal G K n h s ≤ ((H:ℝ) - h.val) / H := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨by unfold gridVal; positivity, ?_⟩
  have h1 : (n h s).val ≤ K * (H - h.val) := by
    have h2 := (n h s).isLt
    have h3 : gridBound H K h ≤ K * (H - h.val) := by
      unfold gridBound
      split_ifs <;> omega
    omega
  have h4 : h.val ≤ H := Nat.lt_succ_iff.1 h.isLt
  have h5 : ((n h s).val : ℝ) ≤ (K:ℝ) * ((H:ℝ) - h.val) := by
    have : (((n h s).val : ℕ) : ℝ) ≤ ((K * (H - h.val) : ℕ) : ℝ) := by exact_mod_cast h1
    simpa [Nat.cast_sub h4] using this
  unfold gridVal
  rw [div_le_div_iff₀ (mul_pos hHr hKr) hHr]
  have := mul_le_mul_of_nonneg_right h5 hHr.le
  linarith

lemma grid_unit (hH : 0 < H) (hK : 0 < K) (n : GridPt G K) (h : Fin (H + 1)) (s : G.St h) :
    0 ≤ gridVal G K n h s ∧ gridVal G K n h s ≤ 1 := by
  have h1 := grid_bounds hH hK n h s
  refine ⟨h1.1, le_trans h1.2 ?_⟩
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  rw [div_le_one hHr]
  have : (0:ℝ) ≤ h.val := Nat.cast_nonneg _
  linarith

lemma value_last (μ : LPolicy G) (ν : OPolicy G) (s : G.St (Fin.last H)) :
    value G μ ν (Fin.last H) s = 0 := by
  unfold value
  rw [Fin.reverseInduction_last]

lemma value_castSucc (μ : LPolicy G) (ν : OPolicy G) (i : Fin H) (s : G.St i.castSucc) :
    value G μ ν i.castSucc s = stageVal G i (μ i s) (ν i s) (value G μ ν i.succ) s := by
  conv_lhs => unfold value
  rw [Fin.reverseInduction_castSucc]
  rfl

lemma value_bounds (μ : LPolicy G) (ν : OPolicy G) (hμ : IsLPolicy G μ) (hν : IsOPolicy G ν)
    (h : Fin (H + 1)) (s : G.St h) : 0 ≤ value G μ ν h s ∧ value G μ ν h s ≤ (H:ℝ) - h.val := by
  induction h using Fin.reverseInduction with
  | last =>
    rw [value_last, Fin.val_last, sub_self]
    exact ⟨le_rfl, le_rfl⟩
  | cast i ih =>
    have hPV : ∀ a b, 0 ≤ PV G i (value G μ ν i.succ) s a b ∧
        PV G i (value G μ ν i.succ) s a b ≤ (H:ℝ) - (i.val + 1) := by
      intro a b
      refine ⟨Finset.sum_nonneg (fun s' _ => mul_nonneg (G.trans_nonneg _ _ _ _ _) (ih s').1), ?_⟩
      unfold PV
      calc ∑ s', G.trans i s a b s' * value G μ ν i.succ s'
          ≤ ∑ s', G.trans i s a b s' * ((H:ℝ) - (i.val + 1)) :=
            Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left
              (by simpa using (ih s').2) (G.trans_nonneg _ _ _ _ _))
        _ = _ := by rw [← Finset.sum_mul, G.trans_sum, one_mul]
    rw [value_castSucc, Fin.val_castSucc]
    unfold stageVal
    refine ⟨Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      mul_nonneg (mul_nonneg ((hμ i s).1 a) ((hν i s).1 b))
        (add_nonneg (G.loss_nonneg _ _ _ _) (hPV a b).1))), ?_⟩
    have e : ∑ a, ∑ b, μ i s a * ν i s b * ((H:ℝ) - i.val) = (H:ℝ) - i.val := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, (hν i s).2, one_mul, (hμ i s).2]
    refine le_trans ?_ e.le
    refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((hμ i s).1 a) ((hν i s).1 b))))
    have h1 := G.loss_le_one i s a b
    have h2 := (hPV a b).2
    linarith

lemma meas_value (I : Interaction G K Ω P) (k : Fin K) (h : Fin (H + 1)) (s : G.St h) :
    Measurable[I.filt (toLex (k, 0))] (fun ω => value G (I.lpol k ω) (I.opol k ω) h s) := by
  induction h using Fin.reverseInduction with
  | last =>
    simp only [value_last]
    exact measurable_const
  | cast i ih =>
    simp only [value_castSucc]
    unfold stageVal PV
    refine Finset.measurable_sum _ (fun a _ => Finset.measurable_sum _ (fun b _ => ?_))
    refine ((meas_lpol I k i s a).mul (meas_opol I k i s b)).mul (measurable_const.add ?_)
    exact Finset.measurable_sum _ (fun s' _ => measurable_const.mul (ih s'))

/-- Measurability of the loss vector, the potential and the one-step quantity of an episode. -/
lemma meas_g {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω}
    (I : Interaction G K Ω P) (lam : ℝ) (R : Run (grid G K) lam I) (k : Fin K) (hm : I.filt (toLex (k, Fin.last H)) ≤ m)
    (h : Fin H) (s : G.St h.castSucc) (v : GridPt G K) (a : G.Act h) :
    Measurable[m] (fun ω => R.g k ω h s v a) := by
  have h0 : I.filt (toLex (k, 0)) ≤ m :=
    le_trans (filt_mono I (Or.inr ⟨rfl, Fin.le_last _⟩)) hm
  have mw : Measurable[m] (fun ω => R.w k.castSucc ω v) :=
    ((measurable_pi_apply v).comp (R.w_meas k)).mono h0 le_rfl
  have mπ : ∀ v, Measurable[m] (fun ω => R.pi k.castSucc ω h s v a) := fun v =>
    ((measurable_pi_apply a).comp ((measurable_pi_apply v).comp ((measurable_pi_apply s).comp
      ((measurable_pi_apply h).comp (R.pi_meas k))))).mono h0 le_rfl
  have mq : ∀ v, Measurable[m] (fun ω => R.q k ω h s v) := fun v =>
    ((measurable_pi_apply v).comp ((measurable_pi_apply s).comp
      ((measurable_pi_apply h).comp (R.q_meas k)))).mono h0 le_rfl
  have mμ : Measurable[m] (fun ω => mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a) := by
    unfold mixPol
    exact Finset.measurable_sum _ (fun v _ => (mq v).mul (mπ v))
  have le_last : ∀ h' : Fin (H + 1), I.filt (toLex (k, h')) ≤ m := fun h' =>
    le_trans (filt_mono I (Or.inr ⟨rfl, Fin.le_last _⟩)) hm
  have mst : Measurable[m] (I.st k h.castSucc) := (I.st_meas k _).mono (le_last _) le_rfl
  have mst' : Measurable[m] (I.st k h.succ) := (I.st_meas k _).mono (le_last _) le_rfl
  have mact : Measurable[m] (I.act k h) := (I.act_meas k h).mono (le_last _) le_rfl
  have mopp : Measurable[m] (I.opp k h) := (I.opp_meas k h).mono (le_last _) le_rfl
  have mX : Measurable[m] (fun ω => (I.st k h.castSucc ω, I.act k h ω, I.opp k h ω,
      I.st k h.succ ω)) := mst.prodMk (mact.prodMk (mopp.prodMk mst'))
  set F : G.St h.castSucc × G.Act h × G.Opp h × G.St h.succ → Ω → ℝ := fun x ω =>
    R.q k ω h s v * (if x.1 = s then 1 else 0) / R.w k.castSucc ω v *
      ((if x.1 = s ∧ x.2.1 = a then 1 else 0) /
          (mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a +
            lam * R.q k ω h s v / R.w k.castSucc ω v) *
        (G.loss h x.1 x.2.1 x.2.2.1 / (H:ℝ) + gridVal G K v h.succ x.2.2.2)
        - gridVal G K v h.castSucc s) with hF
  have e : (fun ω => R.g k ω h s v a) = fun ω =>
      F (I.st k h.castSucc ω, I.act k h ω, I.opp k h ω, I.st k h.succ ω) ω := rfl
  rw [e]
  refine @meas_sel Ω m _ _ _ _ _ _ mX F (fun x => ?_)
  rw [hF]
  exact (((mq v).mul measurable_const).div mw).mul
    (((measurable_const.div (mμ.add ((measurable_const.mul (mq v)).div mw))).mul
      measurable_const).sub measurable_const)

end Dev.B3

open MeasureTheory Dev.Prob Dev.Common Dev.B3 Dev.Kern Dev.KL GraphAlignment.Impossible in
theorem chk_lemma_B_3 {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) (G : Game H) (A : ℕ)
    (hA : ∀ h, Fintype.card (G.Act h) ≤ A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (I : Interaction G K Ω P)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / (2 * (G.numStates : ℝ)))
    (R : Run (grid G K) lam I) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P {ω | ∃ (v : (grid G K).C) (x : LPolicy G), IsLPolicy G x ∧
      ((H : ℝ) * Real.log (Fintype.card (grid G K).C) + (G.numStates : ℝ) * Real.log A +
          (H : ℝ) * Real.log (2 / δ)) / lam + 2 * ((A : ℝ) + 1) * G.numStates * lam * K <
        ∑ k : Fin K, (value G (I.lpol k ω) (I.opol k ω) 0 (I.st k 0 ω) / (H : ℝ) -
          pairing (grid G K) (cmpW (grid G K) v) (cmpPi (grid G K) x) (R.g k ω))} ≤
      ENNReal.ofReal (δ / 2) := by
  have hH0 : 0 < H := by omega
  have hK0 : 0 < K := by omega
  have hHr : (0:ℝ) < H := by exact_mod_cast hH0
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  set S : ℝ := (G.numStates : ℝ) with hS
  have hSsum : ∑ h : Fin H, ∑ _s : G.St h.castSucc, (1:ℝ) = S := by
    rw [hS]
    unfold Game.numStates
    push_cast
    exact Finset.sum_congr rfl (fun h _ => by simp)
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  set cc : ℝ := 2 * ((A : ℝ) + 1) * S * lam with hcc
  have hcc0 : 0 ≤ cc := by rw [hcc]; positivity
  have hB1 := fun ω k => lemma_B_1 hH hK G A hA I lam hlam0 hlam R ω k
  have hw0 : ∀ ω (j : Fin (K + 1)) v, 0 < R.w j ω v := fun ω j v => (hB1 ω ⟨0, hK0⟩).1 j v
  have hπ0 : ∀ ω (j : Fin (K + 1)) h s v a, 0 < R.pi j ω h s v a :=
    fun ω j => (hB1 ω ⟨0, hK0⟩).2.1 j
  have hjoint := fun (j : Fin (K + 1)) ω => run_joint R j ω
  -- the potential and the normalized value
  set Q : Fin K → Ω → ℝ := fun k ω =>
    potQ (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.g k ω) with hQ
  set L : Fin K → Ω → ℝ := fun k ω =>
    value G (I.lpol k ω) (I.opol k ω) 0 (I.st k 0 ω) / (H : ℝ) with hL
  have hMk0 : ∀ k ω h s v, 0 < Mk (grid G K) lam (R.pi k.castSucc ω) (R.g k ω) h s v := by
    intro k ω h s v
    unfold Mk
    exact Finset.sum_pos (fun a _ => mul_pos (hπ0 _ _ _ _ _ _) (Real.exp_pos _))
      Finset.univ_nonempty
  have hlg : ∀ (k : Fin K) ω h s (v : GridPt G K) a, -lam * R.g k ω h s v a ≤ 1 := by
    intro k ω h s v a
    set η := lam * R.q k ω h s v / R.w k.castSucc ω v with hη
    have hq := (R.q_feasible k ω)
    have hq0 : 0 ≤ R.q k ω h s v := (hq.1 h s).1 v
    have hη0 : 0 ≤ η := div_nonneg (mul_nonneg hlam0.le hq0) (hw0 _ _ _).le
    have hη1 : η ≤ 1 := (div_le_one (hw0 _ _ _)).2 (hq.2.2 h s v)
    have hv := grid_unit hH0 hK0 v h.castSucc s
    have hYh : 0 ≤ Yhat (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω)
        (I.traj k ω) h s v a := by
      unfold Yhat eta
      refine mul_nonneg (div_nonneg (by split_ifs <;> norm_num) (add_nonneg ?_ hη0)) ?_
      · unfold mixPol
        exact Finset.sum_nonneg (fun u _ => mul_nonneg ((hq.1 h s).1 u) (hπ0 _ _ _ _ _ _).le)
      · exact add_nonneg (div_nonneg (G.loss_nonneg _ _ _ _) hHr.le)
          (grid_unit hH0 hK0 v h.succ _).1
    have e : -lam * R.g k ω h s v a =
        (η * (if (I.traj k ω).st h.castSucc = s then (1:ℝ) else 0)) *
          (gridVal G K v h.castSucc s - Yhat (grid G K) lam (R.w k.castSucc ω)
            (R.pi k.castSucc ω) (R.q k ω) (I.traj k ω) h s v a) := by
      have : (grid G K).val v h.castSucc s = gridVal G K v h.castSucc s := rfl
      simp only [Run.g, gEst, hη, this]
      ring
    rw [e]
    set i : ℝ := (if (I.traj k ω).st h.castSucc = s then (1:ℝ) else 0) with hi
    have hi0 : 0 ≤ i := by rw [hi]; split_ifs <;> norm_num
    have hi1 : i ≤ 1 := by rw [hi]; split_ifs <;> norm_num
    have h1 : η * i ≤ 1 := mul_le_one₀ hη1 hi0 hi1
    have h2 : 0 ≤ η * i := mul_nonneg hη0 hi0
    refine le_trans (mul_le_mul_of_nonneg_left (show _ ≤ (1:ℝ) by linarith [hv.2]) h2) ?_
    linarith
  have hMke : ∀ k ω h s v, Mk (grid G K) lam (R.pi k.castSucc ω) (R.g k ω) h s v
      ≤ Real.exp 1 := by
    intro k ω h s v
    unfold Mk
    have e1 : ∑ a : G.Act h, R.pi k.castSucc ω h s v a * Real.exp 1 = Real.exp 1 := by
      rw [← Finset.sum_mul, ((hjoint k.castSucc ω).2 h s v).2, one_mul]
    exact le_trans (Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (hlg k ω h s v a)) (hπ0 _ _ _ _ _ _).le)) e1.le
  have hQ0 : ∀ k ω, 0 < Q k ω := by
    intro k ω
    simp only [hQ]
    unfold potQ
    exact Finset.sum_pos (fun v _ => mul_pos (hw0 _ _ _) (Real.rpow_pos_of_pos
      (Finset.prod_pos (fun h _ => Finset.prod_pos (fun s _ => hMk0 k ω h s v))) _))
      Finset.univ_nonempty
  have hQb : ∀ k ω, Q k ω ≤ Real.exp S := by
    intro k ω
    simp only [hQ]
    unfold potQ
    have hprod : ∀ v : GridPt G K, (∏ h : Fin H, ∏ s : G.St h.castSucc,
        Mk (grid G K) lam (R.pi k.castSucc ω) (R.g k ω) h s v) ≤ Real.exp S := by
      intro v
      rw [← hSsum, Real.exp_sum]
      refine Finset.prod_le_prod (fun h _ => (Finset.prod_pos (fun s _ => hMk0 k ω h s v)).le)
        (fun h _ => ?_)
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun s _ => (hMk0 k ω h s v).le) (fun s _ => hMke k ω h s v)
    have hb : ∀ v : GridPt G K, (∏ h : Fin H, ∏ s : G.St h.castSucc,
        Mk (grid G K) lam (R.pi k.castSucc ω) (R.g k ω) h s v) ^ ((H:ℝ)⁻¹) ≤ Real.exp S := by
      intro v
      have h0 : 0 ≤ ∏ h : Fin H, ∏ s : G.St h.castSucc,
          Mk (grid G K) lam (R.pi k.castSucc ω) (R.g k ω) h s v :=
        (Finset.prod_pos (fun h _ => Finset.prod_pos (fun s _ => hMk0 k ω h s v))).le
      refine le_trans (Real.rpow_le_rpow h0 (hprod v) (by positivity)) ?_
      have h1 : (1:ℝ) ≤ Real.exp S := Real.one_le_exp hS0
      calc Real.exp S ^ ((H:ℝ)⁻¹) ≤ Real.exp S ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (inv_le_one_of_one_le₀ hH1)
        _ = Real.exp S := Real.rpow_one _
    change ∑ v : GridPt G K, R.w k.castSucc ω v * _ ≤ _
    have e1 : ∑ v : GridPt G K, R.w k.castSucc ω v * Real.exp S = Real.exp S := by
      have : ∑ v : GridPt G K, R.w k.castSucc ω v = 1 := (hjoint k.castSucc ω).1.2
      exact (Finset.sum_mul _ _ _).symm.trans (by rw [this, one_mul])
    exact le_trans (Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hb v)
      (hw0 _ _ _).le)) e1.le
  have hL01 : ∀ k ω, 0 ≤ L k ω ∧ L k ω ≤ 1 := by
    intro k ω
    have := value_bounds _ _ (I.lpol_valid k ω) (I.opol_valid k ω) 0 (I.st k 0 ω)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at this
    exact ⟨div_nonneg this.1 hHr.le, (div_le_one hHr).2 this.2⟩
  have hLm : ∀ k, Measurable[I.filt (toLex (k, 0))] (L k) := by
    intro k
    simp only [hL]
    refine Measurable.div_const ?_ _
    exact @meas_sel Ω (I.filt (toLex (k, 0))) _ _ _ _ _ _ (I.st_meas k 0)
      (fun s ω => value G (I.lpol k ω) (I.opol k ω) 0 s) (fun s => meas_value I k 0 s)
  have hMkm : ∀ (k : Fin K) h s (v : GridPt G K), Measurable[I.filt (toLex (k, Fin.last H))]
      (fun ω => Mk (grid G K) lam (R.pi k.castSucc ω) (R.g k ω) h s v) := by
    intro k h s v
    have h0 : I.filt (toLex (k, 0)) ≤ I.filt (toLex (k, Fin.last H)) :=
      filt_mono I (Or.inr ⟨rfl, Fin.le_last _⟩)
    have mπ : ∀ a, Measurable[I.filt (toLex (k, Fin.last H))]
        (fun ω => R.pi k.castSucc ω h s v a) := fun a =>
      ((measurable_pi_apply a).comp ((measurable_pi_apply v).comp ((measurable_pi_apply s).comp
        ((measurable_pi_apply h).comp (R.pi_meas k))))).mono h0 le_rfl
    have mg : ∀ a, Measurable[I.filt (toLex (k, Fin.last H))] (fun ω => R.g k ω h s v a) :=
      fun a => meas_g (I.filt (toLex (k, Fin.last H))) I lam R k le_rfl h s v a
    unfold Mk
    change Measurable[I.filt (toLex (k, Fin.last H))] (fun ω => ∑ a, R.pi k.castSucc ω h s v a *
      Real.exp (-lam * R.g k ω h s v a))
    exact Finset.measurable_sum _ (fun a _ => (mπ a).mul (Real.measurable_exp.comp
      (measurable_const.mul (mg a))))
  have hwm : ∀ (k : Fin K) (v : GridPt G K), Measurable[I.filt (toLex (k, 0))]
      (fun ω => R.w k.castSucc ω v) := fun k v => (measurable_pi_apply v).comp (R.w_meas k)
  have hQm : ∀ (k : Fin K), Measurable[I.filt (toLex (k, Fin.last H))] (Q k) := by
    intro k
    have h0 : I.filt (toLex (k, 0)) ≤ I.filt (toLex (k, Fin.last H)) :=
      filt_mono I (Or.inr ⟨rfl, Fin.le_last _⟩)
    have mw : ∀ v : GridPt G K, Measurable[I.filt (toLex (k, Fin.last H))]
        (fun ω => R.w k.castSucc ω v) := fun v => (hwm k v).mono h0 le_rfl
    simp only [hQ]
    unfold potQ
    change Measurable[I.filt (toLex (k, Fin.last H))] (fun ω => ∑ v : GridPt G K,
      R.w k.castSucc ω v * (∏ h : Fin H, ∏ s : G.St h.castSucc,
        Mk (grid G K) lam (R.pi k.castSucc ω) (R.g k ω) h s v) ^ ((H:ℝ)⁻¹))
    refine Finset.measurable_sum _ (fun v _ => (mw v).mul (Measurable.pow_const ?_ _))
    exact Finset.measurable_prod _ (fun h _ => Finset.measurable_prod _
      (fun s _ => hMkm k h s v))
  have hQma : ∀ k, Measurable (Q k) := fun k => (hQm k).mono (I.filt.le _) le_rfl
  -- conditional bound on one episode
  set X : Fin K → Ω → ℝ := fun k ω => Q k ω * Real.exp (lam / H * (L k ω - cc)) with hX
  set C0 : ℝ := Real.exp S * Real.exp (lam / H) with hC0
  have hX0 : ∀ k ω, 0 < X k ω := fun k ω => mul_pos (hQ0 k ω) (Real.exp_pos _)
  have hXC : ∀ k ω, X k ω ≤ C0 := by
    intro k ω
    refine mul_le_mul (hQb k ω) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
    have : L k ω - cc ≤ 1 := by linarith [(hL01 k ω).2]
    exact mul_le_of_le_one_right (div_nonneg hlam0.le hHr.le) this
  have hXE : ∀ k : Fin K, P[X k | I.filt (toLex (k, 0))] ≤ᵐ[P] fun _ => 1 := by
    intro k
    set c : Ω → ℝ := fun ω => Real.exp (lam / H * (L k ω - cc)) with hc
    have hcm : Measurable[I.filt (toLex (k, 0))] c :=
      Real.measurable_exp.comp (measurable_const.mul ((hLm k).sub measurable_const))
    have hQmb : Measurable (Q k) := hQma k
    have hQi : Integrable (Q k) P := integrable_bdd hQmb (Real.exp S) (fun ω => by
      rw [abs_of_pos (hQ0 k ω)]; exact hQb k ω)
    have hXi : Integrable (X k) P := integrable_bdd
      (hQmb.mul (hcm.mono (I.filt.le _) le_rfl)) C0 (fun ω => by
        change |X k ω| ≤ C0
        rw [abs_of_pos (hX0 k ω)]; exact hXC k ω)
    set F : Fin H → Ω → ℝ := fun h ω => ∑ v : GridPt G K, R.w k.castSucc ω v *
      (Mk (grid G K) lam (R.pi k.castSucc ω) (R.g k ω) h (I.st k h.castSucc ω) v - 1) with hF
    have hFm : ∀ h, Measurable (F h) := by
      intro h
      refine Finset.measurable_sum _ (fun v _ => ((hwm k v).mono (I.filt.le _) le_rfl).mul
        (Measurable.sub ?_ measurable_const))
      exact meas_sel (I.st k h.castSucc) ((I.st_meas k _).mono (I.filt.le _) le_rfl)
        (fun s ω => Mk (grid G K) lam (R.pi k.castSucc ω) (R.g k ω) h s v)
        (fun s => (hMkm k h s v).mono (I.filt.le _) le_rfl)
    have hFb : ∀ h ω, |F h ω| ≤ Real.exp 1 + 1 := by
      intro h ω
      simp only [hF]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have e1 : ∑ v : GridPt G K, R.w k.castSucc ω v * (Real.exp 1 + 1) = Real.exp 1 + 1 := by
        have : ∑ v : GridPt G K, R.w k.castSucc ω v = 1 := (hjoint k.castSucc ω).1.2
        exact (Finset.sum_mul _ _ _).symm.trans (by rw [this, one_mul])
      refine le_trans (Finset.sum_le_sum (fun v _ => ?_)) e1.le
      have hw1 : 0 ≤ R.w k.castSucc ω v := (hw0 ω k.castSucc v).le
      rw [abs_mul, abs_of_nonneg hw1]
      refine mul_le_mul_of_nonneg_left ?_ hw1
      rw [abs_le]
      have h1 := hMk0 k ω h (I.st k h.castSucc ω) v
      have h2 := hMke k ω h (I.st k h.castSucc ω) v
      exact ⟨by linarith [Real.exp_pos 1], by linarith⟩
    have hFi : ∀ h, Integrable (F h) P := fun h => integrable_bdd (hFm h) _ (hFb h)
    -- the F^k-measurable coefficients
    set gs : (h : Fin H) → G.St h.castSucc → Ω → ℝ := fun h s ω =>
      -lam * ∑ v : GridPt G K, R.q k ω h s v *
          (∑ a, R.pi k.castSucc ω h s v a * Ytab G (I.opol k ω) (gridVal G K v) h s a -
            gridVal G K v h.castSucc s)
        + lam ^ 2 * Jbar (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) h s with hgs
    have mπ : ∀ h s (v : GridPt G K) a, Measurable[I.filt (toLex (k, 0))]
        (fun ω => R.pi k.castSucc ω h s v a) := fun h s v a =>
      (measurable_pi_apply a).comp ((measurable_pi_apply v).comp ((measurable_pi_apply s).comp
        ((measurable_pi_apply h).comp (R.pi_meas k))))
    have mq : ∀ h s (v : GridPt G K), Measurable[I.filt (toLex (k, 0))]
        (fun ω => R.q k ω h s v) := fun h s v =>
      (measurable_pi_apply v).comp ((measurable_pi_apply s).comp
        ((measurable_pi_apply h).comp (R.q_meas k)))
    have mμ : ∀ h s a, Measurable[I.filt (toLex (k, 0))]
        (fun ω => mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a) := by
      intro h s a
      unfold mixPol
      exact Finset.measurable_sum _ (fun v _ => (mq h s v).mul (mπ h s v a))
    have mY : ∀ h s (v : GridPt G K) a, Measurable[I.filt (toLex (k, 0))]
        (fun ω => Ytab G (I.opol k ω) (gridVal G K v) h s a) := by
      intro h s v a
      unfold Ytab
      exact Finset.measurable_sum _ (fun b _ => (meas_opol I k h s b).mul measurable_const)
    have mJ : ∀ h s, Measurable[I.filt (toLex (k, 0))]
        (fun ω => Jbar (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) h s) := by
      intro h s
      unfold Jbar
      change Measurable[I.filt (toLex (k, 0))] (fun ω => 2 * ∑ v : GridPt G K,
        R.q k ω h s v ^ 2 / R.w k.castSucc ω v * (1 + ∑ a, R.pi k.castSucc ω h s v a /
          mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a))
      refine measurable_const.mul (Finset.measurable_sum _ (fun v _ => ?_))
      refine (((mq h s v).pow_const 2).div (hwm k v)).mul (measurable_const.add ?_)
      exact Finset.measurable_sum _ (fun a _ => (mπ h s v a).div (mμ h s a))
    have hgsm : ∀ h s, Measurable[I.filt (toLex (k, 0))] (gs h s) := by
      intro h s
      refine (measurable_const.mul (Finset.measurable_sum _ (fun v _ => (mq h s v).mul
        (Measurable.sub ?_ measurable_const)))).add (measurable_const.mul (mJ h s))
      exact Finset.measurable_sum _ (fun a _ => (mπ h s v a).mul (mY h s v a))
    set Bg : ℝ := lam + lam ^ 2 * (2 / lam * (1 + A)) with hBg
    have hgsb : ∀ h s ω, |gs h s ω| ≤ Bg := by
      intro h s ω
      have hq := R.q_feasible k ω
      have hq0 : ∀ v : GridPt G K, 0 ≤ R.q k ω h s v := (hq.1 h s).1
      have hq1 : ∑ v : GridPt G K, R.q k ω h s v = 1 := (hq.1 h s).2
      have hπs := fun v : GridPt G K => (hjoint k.castSucc ω).2 h s v
      have hY : ∀ (v : GridPt G K) a, 0 ≤ Ytab G (I.opol k ω) (gridVal G K v) h s a ∧
          Ytab G (I.opol k ω) (gridVal G K v) h s a ≤ 1 := by
        intro v a
        have hν := I.opol_valid k ω h s
        have hb : ∀ b, 0 ≤ G.loss h s a b / (H:ℝ) + PV G h (gridVal G K v h.succ) s a b ∧
            G.loss h s a b / (H:ℝ) + PV G h (gridVal G K v h.succ) s a b ≤ 1 := by
          intro b
          have h1 : ∀ s', 0 ≤ gridVal G K v h.succ s' ∧
              gridVal G K v h.succ s' ≤ ((H:ℝ) - (h.val + 1)) / H := fun s' => by
            simpa using grid_bounds hH0 hK0 v h.succ s'
          have h2 : 0 ≤ PV G h (gridVal G K v h.succ) s a b :=
            Finset.sum_nonneg (fun s' _ => mul_nonneg (G.trans_nonneg _ _ _ _ _) (h1 s').1)
          have h3 : PV G h (gridVal G K v h.succ) s a b ≤ ((H:ℝ) - (h.val + 1)) / H := by
            unfold PV
            refine le_trans (Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (h1 s').2
              (G.trans_nonneg _ _ _ _ _))) ?_
            rw [← Finset.sum_mul, G.trans_sum, one_mul]
          have h4 : G.loss h s a b / (H:ℝ) ≤ 1 / H :=
            div_le_div_of_nonneg_right (G.loss_le_one _ _ _ _) hHr.le
          refine ⟨add_nonneg (div_nonneg (G.loss_nonneg _ _ _ _) hHr.le) h2, ?_⟩
          have h5 : 1 / (H:ℝ) + ((H:ℝ) - (h.val + 1)) / H ≤ 1 := by
            rw [← add_div, div_le_one hHr]
            have : (0:ℝ) ≤ h.val := Nat.cast_nonneg _
            linarith
          linarith
        unfold Ytab
        refine ⟨Finset.sum_nonneg (fun b _ => mul_nonneg (hν.1 b) (hb b).1), ?_⟩
        exact le_trans (Finset.sum_le_sum (fun b _ => mul_le_of_le_one_right (hν.1 b) (hb b).2))
          hν.2.le
      have hres : |∑ v : GridPt G K, R.q k ω h s v *
          (∑ a, R.pi k.castSucc ω h s v a * Ytab G (I.opol k ω) (gridVal G K v) h s a -
            gridVal G K v h.castSucc s)| ≤ 1 := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans
          (Finset.sum_le_sum (fun v _ => ?_)) hq1.le)
        rw [abs_mul, abs_of_nonneg (hq0 v)]
        refine mul_le_of_le_one_right (hq0 v) ?_
        have h1 : 0 ≤ ∑ a, R.pi k.castSucc ω h s v a *
            Ytab G (I.opol k ω) (gridVal G K v) h s a :=
          Finset.sum_nonneg (fun a _ => mul_nonneg ((hπs v).1 a) (hY v a).1)
        have h2 : ∑ a, R.pi k.castSucc ω h s v a *
            Ytab G (I.opol k ω) (gridVal G K v) h s a ≤ 1 :=
          le_trans (Finset.sum_le_sum (fun a _ => mul_le_of_le_one_right ((hπs v).1 a)
            (hY v a).2)) (hπs v).2.le
        have h3 := grid_unit hH0 hK0 v h.castSucc s
        rw [abs_le]
        exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
      have hμ0 : ∀ a, 0 ≤ mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a := fun a =>
        Finset.sum_nonneg (fun v _ => mul_nonneg (hq0 v) ((hπs v).1 a))
      have hJ0 : 0 ≤ Jbar (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) h s := by
        unfold Jbar
        refine mul_nonneg zero_le_two (Finset.sum_nonneg (fun v _ => ?_))
        exact mul_nonneg (div_nonneg (sq_nonneg _) (hw0 _ _ _).le) (add_nonneg zero_le_one
          (Finset.sum_nonneg (fun a _ => div_nonneg ((hπs v).1 a) (hμ0 a))))
      have hJ1 : Jbar (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) h s
          ≤ 2 / lam * (1 + A) := by
        unfold Jbar
        change 2 * (∑ v : GridPt G K, R.q k ω h s v ^ 2 / R.w k.castSucc ω v *
          (1 + ∑ a, R.pi k.castSucc ω h s v a /
            mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s a)) ≤ _
        set μ := mixPol (grid G K) (R.q k ω) (R.pi k.castSucc ω) h s with hμ
        have h1 : ∀ v : GridPt G K, R.q k ω h s v ^ 2 / R.w k.castSucc ω v *
            (1 + ∑ a, R.pi k.castSucc ω h s v a / μ a)
            ≤ 1 / lam * (R.q k ω h s v + ∑ a, R.q k ω h s v * R.pi k.castSucc ω h s v a / μ a) := by
          intro v
          have h2 : R.q k ω h s v / R.w k.castSucc ω v ≤ 1 / lam := by
            refine (div_le_div_iff₀ (hw0 _ _ _) hlam0).2 ?_
            rw [one_mul, mul_comm]
            exact hq.2.2 h s v
          have h3 : R.q k ω h s v ^ 2 / R.w k.castSucc ω v *
              (1 + ∑ a, R.pi k.castSucc ω h s v a / μ a)
              = R.q k ω h s v / R.w k.castSucc ω v *
                (R.q k ω h s v + ∑ a, R.q k ω h s v * R.pi k.castSucc ω h s v a / μ a) := by
            have : ∑ a, R.q k ω h s v * R.pi k.castSucc ω h s v a / μ a
                = R.q k ω h s v * ∑ a, R.pi k.castSucc ω h s v a / μ a := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun a _ => by ring)
            rw [this]
            ring
          rw [h3]
          refine mul_le_mul_of_nonneg_right h2 (add_nonneg (hq0 v) (Finset.sum_nonneg
            (fun a _ => div_nonneg (mul_nonneg (hq0 v) ((hπs v).1 a)) (hμ0 a))))
        have h4 : ∑ v : GridPt G K, ∑ a, R.q k ω h s v * R.pi k.castSucc ω h s v a / μ a ≤ A := by
          rw [Finset.sum_comm]
          have h5 : ∀ a, ∑ v : GridPt G K, R.q k ω h s v * R.pi k.castSucc ω h s v a / μ a
              ≤ 1 := by
            intro a
            rw [← Finset.sum_div]
            exact div_self_le_one (μ a)
          refine le_trans (Finset.sum_le_card_nsmul _ _ 1 (fun a _ => h5 a)) ?_
          simp only [Finset.card_univ, nsmul_eq_mul, mul_one]
          exact_mod_cast hA h
        refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun v _ => h1 v))
          zero_le_two) ?_
        rw [← Finset.mul_sum]
        erw [Finset.sum_add_distrib, hq1]
        have h6 := mul_le_mul_of_nonneg_left (add_le_add_left h4 (1:ℝ))
          (show 0 ≤ 2 * (1 / lam) by positivity)
        have e1 : 2 / lam * (1 + (A:ℝ)) = 2 * (1 / lam) * (1 + A) := by ring
        rw [e1, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      have t1 : |(-lam) * ∑ v : GridPt G K, R.q k ω h s v *
          (∑ a, R.pi k.castSucc ω h s v a * Ytab G (I.opol k ω) (gridVal G K v) h s a -
            gridVal G K v h.castSucc s)| ≤ lam := by
        rw [abs_mul, abs_neg, abs_of_pos hlam0]
        exact mul_le_of_le_one_right hlam0.le hres
      have t2 : |lam ^ 2 * Jbar (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) h s|
          ≤ lam ^ 2 * (2 / lam * (1 + A)) := by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hJ0)]
        exact mul_le_mul_of_nonneg_left hJ1 (sq_nonneg _)
      exact le_trans (abs_add_le _ _) (add_le_add t1 t2)
    set χ : (h : Fin H) → G.St h.castSucc → Ω → ℝ := fun h s =>
      {ω | I.st k h.castSucc ω = s}.indicator (fun _ => (1 : ℝ)) with hχ
    have hsm : ∀ (h : Fin H) (s : G.St h.castSucc), MeasurableSet {ω | I.st k h.castSucc ω = s} := fun h s =>
      I.filt.le _ _ (I.st_meas k h.castSucc (measurableSet_singleton s))
    have hχi : ∀ (h : Fin H) (s : G.St h.castSucc), Integrable (χ h s) P := fun h s =>
      (integrable_const (1:ℝ)).indicator (hsm h s)
    have hgχi : ∀ (h : Fin H) (s : G.St h.castSucc), Integrable (gs h s * χ h s) P := by
      intro h s
      refine integrable_bdd (((hgsm h s).mono (I.filt.le _) le_rfl).mul
        (measurable_const.indicator (hsm h s))) Bg (fun ω => ?_)
      rw [Pi.mul_apply, abs_mul]
      have h1 : |χ h s ω| ≤ 1 := by
        simp only [hχ, Set.indicator_apply]
        split_ifs <;> simp
      refine le_trans (mul_le_of_le_one_right (abs_nonneg _) h1) (hgsb h s ω)
    -- one step, conditioned on the episode start
    have hstep : ∀ h : Fin H, P[F h | I.filt (toLex (k, 0))] ≤ᵐ[P]
        fun ω => ∑ s, gs h s ω * (P[χ h s | I.filt (toLex (k, 0))]) ω := by
      intro h
      have hle : I.filt (toLex (k, 0)) ≤ I.filt (toLex (k, h.castSucc)) :=
        filt_mono I (Or.inr ⟨rfl, Fin.zero_le _⟩)
      have h2 := lemma_B_2 hH hK G A hA I lam hlam0 hlam R k h
      set Gh : Ω → ℝ := ∑ s, gs h s * χ h s with hGh
      have hGhi : Integrable Gh P := by
        rw [hGh]
        exact integrable_finsetSum' _ (fun s _ => hgχi h s)
      have h3 : P[F h | I.filt (toLex (k, h.castSucc))] ≤ᵐ[P] Gh := by
        filter_upwards [h2] with ω hω
        refine le_trans hω (le_of_eq ?_)
        rw [hGh, Finset.sum_apply, Finset.sum_eq_single (I.st k h.castSucc ω)]
        · have : ω ∈ {ω' | I.st k h.castSucc ω' = I.st k h.castSucc ω} := rfl
          simp only [Pi.mul_apply, hχ, Set.indicator_of_mem this, mul_one]
          rfl
        · intro s _ hs
          have : ω ∉ {ω' | I.st k h.castSucc ω' = s} := fun h => hs h.symm
          simp [hχ, Set.indicator_of_notMem this]
        · simp
      have h4 := condExp_condExp_of_le (μ := P) (f := F h) hle (I.filt.le _)
      have h5 : P[Gh | I.filt (toLex (k, 0))] =ᵐ[P]
          fun ω => ∑ s, gs h s ω * (P[χ h s | I.filt (toLex (k, 0))]) ω := by
        rw [hGh]
        refine (condExp_finsetSum (fun s _ => hgχi h s) _).trans ?_
        have : ∀ᵐ ω ∂P, ∀ s, (P[gs h s * χ h s | I.filt (toLex (k, 0))]) ω =
            gs h s ω * (P[χ h s | I.filt (toLex (k, 0))]) ω := by
          refine ae_all_iff.2 (fun s => ?_)
          exact condExp_mul_of_stronglyMeasurable_left (hgsm h s).stronglyMeasurable
            (hgχi h s) (hχi h s)
        filter_upwards [this] with ω hω
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl (fun s _ => hω s)
      exact h4.symm.le.trans ((condExp_mono integrable_condExp hGhi h3).trans h5.le)
    -- sum over the steps
    set U : Ω → ℝ := (fun _ => (1:ℝ)) + (H:ℝ)⁻¹ • ∑ h : Fin H, F h with hU
    have hsumi : Integrable (∑ h : Fin H, F h) P := integrable_finsetSum' _ (fun h _ => hFi h)
    have hUi : Integrable U P := (integrable_const 1).add (hsumi.smul _)
    have hQU : Q k ≤ᵐ[P] U := by
      refine Filter.Eventually.of_forall (fun ω => ?_)
      have := (hB1 ω k).2.2.2
      simp only [hQ, hU, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact this
    have hcondU : P[U | I.filt (toLex (k, 0))] =ᵐ[P] fun ω =>
        1 + (H:ℝ)⁻¹ * ∑ h : Fin H, (P[F h | I.filt (toLex (k, 0))]) ω := by
      have h1 := condExp_add (μ := P) (integrable_const (1:ℝ)) (hsumi.smul ((H:ℝ)⁻¹))
        (I.filt (toLex (k, 0)))
      have h2 := condExp_smul (μ := P) ((H:ℝ)⁻¹) (∑ h : Fin H, F h) (I.filt (toLex (k, 0)))
      have h3 := condExp_finsetSum (μ := P) (s := Finset.univ) (f := F) (fun h _ => hFi h)
        (I.filt (toLex (k, 0)))
      have h4 : P[fun _ : Ω => (1:ℝ) | I.filt (toLex (k, 0))] = fun _ => 1 :=
        condExp_const (I.filt.le _) (1:ℝ)
      filter_upwards [h1, h2, h3] with ω h1 h2 h3
      rw [hU, h1, Pi.add_apply, h4, h2, Pi.smul_apply, h3, Finset.sum_apply, smul_eq_mul]
    have hid := visit_residual_identity hH hK G A hA I lam hlam0 hlam R k
    have hQE : ∀ᵐ ω ∂P, (P[Q k | I.filt (toLex (k, 0))]) ω ≤
        Real.exp (lam / H * (cc - L k ω)) := by
      filter_upwards [condExp_mono (m := I.filt (toLex (k, 0))) hQi hUi hQU, hcondU,
        ae_all_iff.2 hstep, hid.2.2.1, hid.2.2.2] with ω h1 h2 h3 h4 h5
      rw [h2] at h1
      set d : (h : Fin H) → G.St h.castSucc → ℝ := fun h s =>
        (P[χ h s | I.filt (toLex (k, 0))]) ω with hd
      change ∑ h : Fin H, ∑ s, d h s * ∑ v : GridPt G K, R.q k ω h s v *
          (∑ a, R.pi k.castSucc ω h s v a * Ytab G (I.opol k ω) (gridVal G K v) h s a -
            gridVal G K v h.castSucc s) =
        L k ω - drift (grid G K) (R.pi k.castSucc ω) (R.q k ω) (effKernel G (I.opol k ω))
          (I.st k 0 ω) at h4
      change ∑ h : Fin H, ∑ s, d h s *
          Jbar (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) h s =
        Jcost (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω)
          (effKernel G (I.opol k ω)) (I.st k 0 ω) at h5
      have h6 : ∑ h : Fin H, ∑ s, gs h s ω * d h s =
          -lam * (L k ω - drift (grid G K) (R.pi k.castSucc ω) (R.q k ω)
              (effKernel G (I.opol k ω)) (I.st k 0 ω))
            + lam ^ 2 * Jcost (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω)
              (effKernel G (I.opol k ω)) (I.st k 0 ω) := by
        rw [← h4, ← h5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        simp only [hgs]
        ring
      -- the minimizing property of the mixing table
      have hPhi : drift (grid G K) (R.pi k.castSucc ω) (R.q k ω) (effKernel G (I.opol k ω))
            (I.st k 0 ω)
          + lam * Jcost (grid G K) (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω)
              (effKernel G (I.opol k ω)) (I.st k 0 ω)
          ≤ 2 * S * ((A:ℝ) + 1) * lam := by
        obtain ⟨q', hq', _, hval⟩ := lemma_B_6 hH hK G A hA lam hlam0 hlam
          (R.w k.castSucc ω) (R.pi k.castSucc ω) (hjoint k.castSucc ω) (I.st k 0 ω)
        refine le_trans ?_ (le_trans (R.q_argmin k ω q' hq') hval)
        exact le_ciSup (obj_bdd lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω)
          (I.st k 0 ω)) ⟨effKernel G (I.opol k ω), hid.1 ω⟩
      have h7 : ∑ h : Fin H, (P[F h | I.filt (toLex (k, 0))]) ω ≤ lam * (cc - L k ω) := by
        refine le_trans (Finset.sum_le_sum (fun h _ => h3 h)) ?_
        change ∑ h : Fin H, ∑ s, gs h s ω * d h s ≤ _
        rw [h6]
        have h8 := mul_le_mul_of_nonneg_left hPhi hlam0.le
        have e : 2 * S * ((A:ℝ) + 1) * lam = cc := by rw [hcc]; ring
        rw [e] at h8
        nlinarith
      refine le_trans h1 ?_
      have h9 := mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 hHr.le)
      have e : (H:ℝ)⁻¹ * (lam * (cc - L k ω)) = lam / H * (cc - L k ω) := by ring
      rw [e] at h9
      have h10 := Real.add_one_le_exp (lam / H * (cc - L k ω))
      linarith
    have h11 : P[c * Q k | I.filt (toLex (k, 0))] =ᵐ[P] c * P[Q k | I.filt (toLex (k, 0))] := by
      refine condExp_mul_of_stronglyMeasurable_left hcm.stronglyMeasurable ?_ hQi
      have : c * Q k = X k := by
        funext ω
        simp only [Pi.mul_apply, hX, hc, mul_comm]
      rw [this]
      exact hXi
    have e : X k = c * Q k := by
      funext ω
      simp only [Pi.mul_apply, hX, hc, mul_comm]
    rw [e]
    filter_upwards [h11, hQE] with ω h1 h2
    rw [h1, Pi.mul_apply]
    refine le_trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (le_of_eq ?_)
    rw [← Real.exp_add]
    have : lam / H * (L k ω - cc) + lam / H * (cc - L k ω) = 0 := by ring
    rw [this, Real.exp_zero]
  -- the supermartingale
  set ℱ : ℕ → MeasurableSpace Ω := fun j =>
    if h : j < K then I.filt (toLex (⟨j, h⟩, 0)) else ‹MeasurableSpace Ω› with hℱ
  set Y : ℕ → Ω → ℝ := fun j ω => if h : j < K then X ⟨j, h⟩ ω else 1 with hY
  have hℱle : ∀ j, ℱ j ≤ ‹MeasurableSpace Ω› := by
    intro j
    simp only [hℱ]
    split_ifs
    · exact I.filt.le _
    · exact le_rfl
  have hℱmono : Monotone ℱ := by
    intro a b hab
    by_cases hb : b < K
    · have ha : a < K := by omega
      simp only [hℱ, dif_pos ha, dif_pos hb]
      rcases hab.eq_or_lt with h | h
      · subst h
        exact le_rfl
      · exact filt_mono I (Or.inl h)
    · have e : ℱ b = ‹MeasurableSpace Ω› := by simp only [hℱ, dif_neg hb]
      rw [e]
      exact hℱle a
  have hYm : ∀ j < K, Measurable[ℱ (j + 1)] (Y j) := by
    intro j hj
    have e : Y j = X ⟨j, hj⟩ := by
      funext ω
      simp only [hY, dif_pos hj]
    have hm : I.filt (toLex (⟨j, hj⟩, Fin.last H)) ≤ ℱ (j + 1) := by
      by_cases h : j + 1 < K
      · simp only [hℱ, dif_pos h]
        exact filt_mono I (Or.inl (Fin.mk_lt_mk.2 (Nat.lt_succ_self j)))
      · simp only [hℱ, dif_neg h]
        exact I.filt.le _
    have h0 : I.filt (toLex (⟨j, hj⟩, 0)) ≤ ℱ (j + 1) :=
      le_trans (filt_mono I (Or.inr ⟨rfl, Fin.le_last _⟩)) hm
    rw [e]
    exact ((hQm _).mono hm le_rfl).mul (Real.measurable_exp.comp (measurable_const.mul
      (((hLm _).mono h0 le_rfl).sub measurable_const)))
  have hYpos : ∀ j ω, 0 < Y j ω := by
    intro j ω
    simp only [hY]
    split_ifs
    · exact hX0 _ _
    · exact one_pos
  have hmain := condExp_prod_le_one (P := P) ℱ hℱmono hℱle Y C0 K hYm
    (fun j _ ω => (hYpos j ω).le)
    (fun j hj ω => by simp only [hY, dif_pos hj]; exact hXC _ _)
    (fun j hj => by
      have e1 : Y j = X ⟨j, hj⟩ := by
        funext ω
        simp only [hY, dif_pos hj]
      have e2 : ℱ j = I.filt (toLex (⟨j, hj⟩, 0)) := by simp only [hℱ, dif_pos hj]
      rw [e1, e2]
      exact hXE _)
  set Z : Ω → ℝ := fun ω => ∏ k : Fin K, X k ω with hZ
  have hZe : (fun ω => ∏ j ∈ Finset.range K, Y j ω) = Z := by
    funext ω
    simp only [hZ]
    rw [← Fin.prod_univ_eq_prod_range (fun j => Y j ω)]
    exact Finset.prod_congr rfl (fun k _ => by simp only [hY, dif_pos k.isLt, Fin.eta])
  rw [hZe] at hmain
  have hZ0 : ∀ ω, 0 < Z ω := fun ω => Finset.prod_pos (fun k _ => hX0 k ω)
  have hZm : Measurable Z :=
    Finset.measurable_prod _ (fun k _ => (hQma k).mul
      (Real.measurable_exp.comp (measurable_const.mul
        (((hLm k).mono (I.filt.le _) le_rfl).sub measurable_const))))
  have hZi : Integrable Z P := by
    refine integrable_bdd hZm (∏ _k : Fin K, C0) (fun ω => ?_)
    rw [abs_of_pos (hZ0 ω)]
    exact Finset.prod_le_prod (fun k _ => (hX0 k ω).le) (fun k _ => hXC k ω)
  have hint : ∫ ω, Z ω ∂P ≤ 1 := by
    rw [← integral_condExp (hℱle 0) (f := Z)]
    refine le_trans (integral_mono_ae integrable_condExp (integrable_const 1) hmain) ?_
    simp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall (fun ω => (hZ0 ω).le)) hZi (2 / δ)
  have hbad : P {ω | 2 / δ ≤ Z ω} ≤ ENNReal.ofReal (δ / 2) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := le_trans hmarkov hint
    rw [div_mul_eq_mul_div, div_le_one hδ0] at h1
    linarith
  refine le_trans (measure_mono ?_) hbad
  rintro ω ⟨v, x, hx, hlt⟩
  rw [Set.mem_setOf_eq]
  by_contra hnot
  rw [not_le] at hnot
  refine absurd hlt (not_lt.2 ?_)
  have hlogZ : Real.log (Z ω) ≤ Real.log (2 / δ) := Real.log_le_log (hZ0 ω) hnot.le
  have hlogZe : Real.log (Z ω) =
      (∑ k, Real.log (Q k ω)) + lam / H * ((∑ k, L k ω) - K * cc) := by
    have h1 : Real.log (Z ω) = ∑ k, Real.log (X k ω) :=
      Real.log_prod (fun k _ => (hX0 k ω).ne')
    have h2 : ∀ k, Real.log (X k ω) = Real.log (Q k ω) + lam / H * (L k ω - cc) := by
      intro k
      simp only [hX]
      rw [Real.log_mul (hQ0 k ω).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [h1, Finset.sum_congr rfl (fun k _ => h2 k), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hz : IsJoint (grid G K) (cmpW (grid G K) v) (cmpPi (grid G K) x) := by
    refine ⟨⟨fun u => by unfold cmpW; split_ifs <;> norm_num, ?_⟩, fun h s _ => hx h s⟩
    unfold cmpW
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  set D : Fin (K + 1) → ℝ := fun j =>
    divRes (grid G K) (cmpW (grid G K) v) (cmpPi (grid G K) x) (R.w j ω) (R.pi j ω) with hD
  have htel : (∑ k : Fin K, D k.castSucc) + D (Fin.last K) = D 0 + ∑ k : Fin K, D k.succ := by
    rw [← Fin.sum_univ_castSucc, ← Fin.sum_univ_succ]
  have hstepD : ∀ k : Fin K, D k.succ - D k.castSucc = (H:ℝ) * Real.log (Q k ω)
      + lam * pairing (grid G K) (cmpW (grid G K) v) (cmpPi (grid G K) x) (R.g k ω) :=
    fun k => (hB1 ω k).2.2.1 _ _ hz
  have hsumD : D (Fin.last K) - D 0 = (H:ℝ) * (∑ k, Real.log (Q k ω))
      + lam * ∑ k, pairing (grid G K) (cmpW (grid G K) v) (cmpPi (grid G K) x) (R.g k ω) := by
    have h1 := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hstepD k)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    linarith
  have hDK : 0 ≤ D (Fin.last K) :=
    divRes_nonneg _ _ hz _ _ (hjoint _ ω) (hw0 ω _) (hπ0 ω _)
  have hD0 : D 0 ≤ (H:ℝ) * Real.log (Fintype.card (grid G K).C) + S * Real.log A := by
    simp only [hD, R.init_w, R.init_pi]
    exact divergence_uniform_start hH hK G A hA v x hx
  rw [Finset.sum_sub_distrib]
  change (∑ k, L k ω) - _ ≤ _
  set sl := ∑ k, Real.log (Q k ω) with hsl
  set sL := ∑ k, L k ω with hsL
  set sp := ∑ k, pairing (grid G K) (cmpW (grid G K) v) (cmpPi (grid G K) x) (R.g k ω) with hsp
  have h1 : sl + lam / H * (sL - K * cc) ≤ Real.log (2 / δ) := hlogZe ▸ hlogZ
  have h2 : -((H:ℝ) * sl) ≤ (H:ℝ) * Real.log (Fintype.card (grid G K).C) + S * Real.log A
      + lam * sp := by linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hHr.le
  have e3 : (H:ℝ) * (sl + lam / H * (sL - K * cc)) = (H:ℝ) * sl + lam * (sL - K * cc) := by
    field_simp
  rw [e3] at h3
  have e4 : 2 * ((A : ℝ) + 1) * S * lam * K = K * cc := by rw [hcc]; ring
  rw [e4]
  have h4 : sL - sp - K * cc ≤ ((H : ℝ) * Real.log (Fintype.card (grid G K).C) + S * Real.log A +
          (H : ℝ) * Real.log (2 / δ)) / lam := by
    rw [le_div_iff₀ hlam0]
    linarith
  linarith

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_lemma_B_3 := @UninformedMG.chk_lemma_B_3
