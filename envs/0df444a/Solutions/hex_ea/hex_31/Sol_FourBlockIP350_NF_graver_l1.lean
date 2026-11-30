-- Prove2me | solution 1 for FourBlockIP350.NF.graver_l1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:12:39.779901+00:00
-- url     : https://prove2.me/submissions/2e5d0cdc-f856-4f4b-affd-a26fda1219ec

import Mathlib
import Theorems.hex_f8.hex_28.Thm_IPProximity_Eisenbrand_steinitz
import Definitions.hex_00.hex_49.Def_FourBlockIP350_NF_GraverBounds
namespace FourBlockIP350.NF.Gen
open FourBlockIP350.Main Matrix
open scoped BigOperators
theorem conf1_iff (a b : ℤ) :
    (0 ≤ a * b ∧ |a| ≤ |b|) ↔ ((0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h2; exact Or.inl ⟨ha, h2⟩
    · rcases eq_or_lt_of_le ha with h | h
      · right; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rcases eq_or_lt_of_le ha with h | h
      · left; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h2; exact Or.inr ⟨by linarith, ha⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨mul_nonneg h1 (by linarith), by
        rw [abs_of_nonneg h1, abs_of_nonneg (by linarith : (0:ℤ) ≤ b)]; exact h2⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos h2 (by linarith), by
        rw [abs_of_nonpos h2, abs_of_nonpos (by linarith : b ≤ 0)]; linarith⟩
theorem conf_iff' {τ : Type} (y x : τ → ℤ) :
    Conformal y x ↔ ∀ j, (0 ≤ y j ∧ y j ≤ x j) ∨ (x j ≤ y j ∧ y j ≤ 0) := by
  unfold FourBlockIP350.Main.Conformal; simp only [conf1_iff]
theorem conf_trans {τ : Type} {g y x : τ → ℤ} (h1 : Conformal g y) (h2 : Conformal y x) :
    Conformal g x := by
  rw [conf_iff'] at *
  intro j; have := h1 j; have := h2 j; omega
theorem conf_sub {τ : Type} {y x : τ → ℤ} (h : Conformal y x) : Conformal (x - y) x := by
  rw [conf_iff'] at *
  intro j; have := h j; simp only [Pi.sub_apply]; omega
theorem conf_refl {τ : Type} (x : τ → ℤ) : Conformal x x := by
  rw [conf_iff']; intro j; omega
def IsMin {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (g : τ → ℤ) : Prop :=
  ∀ h : τ → ℤ, h ≠ 0 → A *ᵥ h = 0 → Conformal h g → h = g
theorem natAbs_sum_pos {τ : Type} [Fintype τ] (z : τ → ℤ) (hz : z ≠ 0) :
    0 < ∑ j, (z j).natAbs := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  have : 0 < (z j).natAbs := Int.natAbs_pos.mpr hj
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => (z j).natAbs)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ j))
theorem decomp_min {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (x : τ → ℤ) (hx : A *ᵥ x = 0) :
    ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, A *ᵥ g = 0 ∧ Conformal g x ∧ g ≠ 0 ∧ IsMin A g) ∧ gs.sum = x := by
  classical
  induction hn : (∑ j, (x j).natAbs) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx0 : x = 0
  · exact ⟨[], by simp, by simp [hx0]⟩
  by_cases hsplit : ∃ y, A *ᵥ y = 0 ∧ Conformal y x ∧ y ≠ 0 ∧ y ≠ x
  · obtain ⟨y, hy, hc, hy0, hyx⟩ := hsplit
    have hc' := (conf_iff' y x).mp hc
    have hsplitN : ∀ j, (x j).natAbs = (y j).natAbs + ((x - y) j).natAbs := by
      intro j; have := hc' j; simp only [Pi.sub_apply]; omega
    have hsum : n = ∑ j, (y j).natAbs + ∑ j, ((x - y) j).natAbs := by
      rw [← hn, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hsplitN j)
    have hxy0 : x - y ≠ 0 := by
      intro h; apply hyx; funext j; have := congrFun h j; simp at this; omega
    obtain ⟨g1, hg1, hs1⟩ := ih _ (by have := natAbs_sum_pos _ hxy0; omega) y hy rfl
    obtain ⟨g2, hg2, hs2⟩ := ih _ (by have := natAbs_sum_pos _ hy0; omega) (x - y)
      (by rw [Matrix.mulVec_sub, hx, hy, sub_zero]) rfl
    refine ⟨g1 ++ g2, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · obtain ⟨a1, a2, a3, a4⟩ := hg1 g h; exact ⟨a1, conf_trans a2 hc, a3, a4⟩
      · obtain ⟨a1, a2, a3, a4⟩ := hg2 g h; exact ⟨a1, conf_trans a2 (conf_sub hc), a3, a4⟩
    · rw [List.sum_append, hs1, hs2]; abel
  · push Not at hsplit
    refine ⟨[x], ?_, by simp⟩
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    exact ⟨hx, conf_refl _, hx0, fun h h0 hA hc => hsplit h hA hc h0⟩
theorem zero_subsum {ρ : Type} [Fintype ρ] (T L : ℕ) (vZ : Fin T → ρ → ℤ)
    (hb : ∀ t r, |vZ t r| ≤ (L : ℤ)) (hs : ∀ r, ∑ t, vZ t r = 0)
    (hlt : (2 * Fintype.card ρ * L + 1) ^ Fintype.card ρ < T) :
    ∃ W : Finset (Fin T), (∃ t ∈ W, True) ∧ (∃ t, t ∉ W) ∧ ∀ r, ∑ t ∈ W, vZ t r = 0 := by
  classical
  set m := Fintype.card ρ
  set v : Fin T → (ρ → ℝ) := fun k r => (vZ k r : ℝ)
  have hvsum : ∑ k, v k = 0 := by
    funext r; simp only [Finset.sum_apply, v, Pi.zero_apply]
    rw [← Int.cast_sum, hs r]; simp
  have hvnorm : ∀ k, ‖v k‖ ≤ (L : ℝ) := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r; simp only [v, Real.norm_eq_abs]
    rw [← Int.cast_abs]; exact_mod_cast hb k r
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin T), ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < k), v (σ j)‖ ≤ (m : ℝ) * L := by
    rcases Nat.eq_zero_or_pos L with hΔ | hΔ
    · refine ⟨1, fun k _ _ => ?_⟩
      have hv0 : ∀ j, v j = 0 := by
        intro j; have := hvnorm j; rw [hΔ] at this; simpa using this
      simp [hv0]; positivity
    · have hdim : Module.finrank ℝ (ρ → ℝ) = m := Module.finrank_fintype_fun_eq_card ℝ
      have hΔr : (0 : ℝ) < L := by exact_mod_cast hΔ
      obtain ⟨σ, hσ⟩ := IPProximity.Eisenbrand.steinitz hdim (fun k => (L : ℝ)⁻¹ • v k)
        (by rw [← Finset.smul_sum, hvsum, smul_zero])
        (by
          intro k; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr]
          rw [inv_mul_le_iff₀ hΔr, mul_one]; exact hvnorm k)
      refine ⟨σ, fun k h1 h2 => ?_⟩
      have := hσ k h1 h2
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr,
        inv_mul_le_iff₀ hΔr] at this
      linarith
  set p : Fin T → ρ → ℤ := fun k r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), vZ (σ i) r
  have hpb : ∀ k r, |p k r| ≤ ((m * L : ℕ) : ℤ) := by
    intro k r
    have h := hσ (k.val + 1) (by omega) (by omega)
    have hf : Finset.univ.filter (fun j : Fin T => (j : ℕ) < k.val + 1) =
        Finset.univ.filter (fun i : Fin T => i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hf] at h
    set F : ρ → ℝ := ∑ j ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), v (σ j) with hF
    have h2 : ‖F r‖ ≤ (m : ℝ) * L := (norm_le_pi_norm F r).trans h
    rw [hF] at h2
    rw [Finset.sum_apply, Real.norm_eq_abs] at h2
    simp only [v] at h2
    rw [← Int.cast_sum, ← Int.cast_abs] at h2
    apply (Int.cast_le (R := ℝ)).mp
    calc _ ≤ (m : ℝ) * L := h2
      _ = _ := by push_cast; ring
  set Bd : ℤ := ((m * L : ℕ) : ℤ)
  set box : Finset (ρ → ℤ) := Fintype.piFinset (fun _ : ρ => Finset.Icc (-Bd) Bd)
  have hbox : box.card = (2 * m * L + 1) ^ m := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    congr 1
    simp only [Bd]; push_cast
    have : (↑m * ↑L + 1 - -(↑m * ↑L) : ℤ) = ((2 * m * L + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcard : box.card < (Finset.univ : Finset (Fin T)).card := by
    rw [hbox, Finset.card_univ, Fintype.card_fin]; exact hlt
  have hmaps : Set.MapsTo p (Finset.univ : Finset (Fin T)) box := by
    intro k _
    simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    intro r; have := hpb k r; rw [abs_le] at this; exact this
  obtain ⟨k1, -, k2, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hT0 : 0 < T := by
    have : 0 < (2 * m * L + 1) ^ m := by positivity
    omega
  obtain ⟨a, b, hab, hpab⟩ : ∃ a b : Fin T, a < b ∧ p a = p b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k1, k2, h, heq⟩
    · exact ⟨k2, k1, h, heq.symm⟩
  set W := Finset.univ.filter (fun i : Fin T => a < i ∧ i ≤ b)
  have hWsum : ∀ r, ∑ i ∈ W, vZ (σ i) r = 0 := by
    intro r
    have hu : Finset.univ.filter (fun i : Fin T => i ≤ b) =
        Finset.univ.filter (fun i : Fin T => i ≤ a) ∪ W := by
      ext i; simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def]; have := Fin.lt_def.mp hab; omega
    have hd : Disjoint (Finset.univ.filter (fun i : Fin T => i ≤ a)) W := by
      rw [Finset.disjoint_left]; intro i hi hi'
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hi hi'
      omega
    have h1 : p b r = p a r + ∑ i ∈ W, vZ (σ i) r := by
      simp only [p]; rw [hu, Finset.sum_union hd]
    rw [hpab] at h1; linarith
  refine ⟨W.map σ.toEmbedding, ⟨σ b, ?_, trivial⟩, ⟨σ ⟨0, hT0⟩, ?_⟩, fun r => ?_⟩
  · simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]; simp [W, hab]
  · simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  · rw [Finset.sum_map]; exact hWsum r
theorem subsum_conf {τ : Type} {T : ℕ} (P : Fin T → τ → ℤ) (x : τ → ℤ)
    (hc : ∀ t, Conformal (P t) x) (hs : ∑ t, P t = x) (W : Finset (Fin T)) :
    Conformal (∑ t ∈ W, P t) x ∧
    (∀ t ∈ W, P t ≠ 0 → ∑ t ∈ W, P t ≠ 0) ∧
    (∀ t ∉ W, P t ≠ 0 → ∑ t ∈ W, P t ≠ x) := by
  classical
  have hsj : ∀ j, ∑ t, P t j = x j := fun j => by rw [← hs, Finset.sum_apply]
  have key : ∀ j, (0 ≤ x j ∧ ∀ t, 0 ≤ P t j) ∨ (x j ≤ 0 ∧ ∀ t, P t j ≤ 0) := by
    intro j
    rcases le_total 0 (x j) with h | h
    · left; refine ⟨h, fun t => ?_⟩; have := (conf_iff' _ _).mp (hc t) j; omega
    · right; refine ⟨h, fun t => ?_⟩; have := (conf_iff' _ _).mp (hc t) j; omega
  have hsub : ∀ j, ∑ t ∈ W, P t j = ∑ t, P t j - ∑ t ∈ Finset.univ \ W, P t j := by
    intro j; rw [← Finset.sum_sdiff (Finset.subset_univ W)]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [conf_iff']; intro j
    rw [Finset.sum_apply]
    rcases key j with ⟨h0, hp⟩ | ⟨h0, hp⟩
    · left
      refine ⟨Finset.sum_nonneg (fun t _ => hp t), ?_⟩
      rw [hsub j, hsj j]
      have : 0 ≤ ∑ t ∈ Finset.univ \ W, P t j := Finset.sum_nonneg (fun t _ => hp t)
      linarith
    · right
      refine ⟨?_, Finset.sum_nonpos (fun t _ => hp t)⟩
      rw [hsub j, hsj j]
      have : ∑ t ∈ Finset.univ \ W, P t j ≤ 0 := Finset.sum_nonpos (fun t _ => hp t)
      linarith
  · intro t ht hne h0
    obtain ⟨j, hj⟩ : ∃ j, P t j ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have h0j : ∑ t ∈ W, P t j = 0 := by rw [← Finset.sum_apply, h0]; rfl
    rcases key j with ⟨-, hp⟩ | ⟨-, hp⟩
    · have := Finset.single_le_sum (f := fun t => P t j) (fun t _ => hp t) ht
      have := hp t; omega
    · have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => -P t j)
        (Finset.singleton_subset_iff.mpr ht) (fun t _ _ => by have := hp t; omega)
      simp only [Finset.sum_singleton, Finset.sum_neg_distrib] at this
      have := hp t; omega
  · intro t ht hne h0
    obtain ⟨j, hj⟩ : ∃ j, P t j ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have h0j : ∑ t ∈ W, P t j = x j := by rw [← Finset.sum_apply, h0]
    have htc : t ∈ Finset.univ \ W := by simp [ht]
    rw [hsub j, hsj j] at h0j
    rcases key j with ⟨-, hp⟩ | ⟨-, hp⟩
    · have := Finset.single_le_sum (f := fun t => P t j) (fun t _ => hp t) htc
      have := hp t; omega
    · have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => -P t j)
        (Finset.singleton_subset_iff.mpr htc) (fun t _ _ => by have := hp t; omega)
      simp only [Finset.sum_singleton, Finset.sum_neg_distrib] at this
      have := hp t; omega
section MB
variable {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
theorem minimal_bound (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ))
    (x : τ → ℤ) (hx : A *ᵥ x = 0)
    (hmin : ∀ y, A *ᵥ y = 0 → Conformal y x → y ≠ 0 → y = x) :
    ∑ j, (x j).natAbs ≤ (2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ := by
  classical
  by_contra hlt
  push Not at hlt
  set T := ∑ j, (x j).natAbs with hT
  set S := Σ j : τ, Fin (x j).natAbs
  have hS : Fintype.card S = T := by simp [S, Fintype.card_sigma, hT]
  set e : Fin T ≃ S := (Fintype.equivFinOfCardEq hS).symm
  set sg : τ → ℤ := fun j => Int.sign (x j)
  set vZ : Fin T → ρ → ℤ := fun k r => A r (e k).1 * sg (e k).1
  set v : Fin T → (ρ → ℝ) := fun k r => (vZ k r : ℝ)
  have hvZsum : ∀ r, ∑ k, vZ k r = 0 := by
    intro r
    have h1 : ∑ k, vZ k r = ∑ s : S, A r s.1 * sg s.1 := by
      exact Equiv.sum_comp e (fun s : S => A r s.1 * sg s.1)
    rw [h1]
    have h2 : ∑ s : S, A r s.1 * sg s.1 = ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j :=
      Fintype.sum_sigma (fun s : S => A r s.1 * sg s.1)
    rw [h2]
    have h3 : ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j = (A *ᵥ x) r := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _
      have := Int.sign_mul_natAbs (x j)
      simp only [sg]; linear_combination (A r j) * this
    rw [h3, hx]; rfl
  have hvsum : ∑ k, v k = 0 := by
    funext r; simp only [Finset.sum_apply, v, Pi.zero_apply]
    rw [← Int.cast_sum, hvZsum r]; simp
  have hvZb : ∀ k r, |vZ k r| ≤ (Δ : ℤ) := by
    intro k r
    simp only [vZ, sg, abs_mul]
    have : |Int.sign (x (e k).1)| ≤ 1 := by
      rcases Int.sign_trichotomy (x (e k).1) with h | h | h <;> rw [h] <;> simp
    have h0 := hA r (e k).1
    calc |A r (e k).1| * |Int.sign (x (e k).1)| ≤ Δ * 1 := by
          apply mul_le_mul h0 this (abs_nonneg _) (by positivity)
      _ = Δ := by ring
  have hvnorm : ∀ k, ‖v k‖ ≤ (Δ : ℝ) := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r; simp only [v, Real.norm_eq_abs]
    rw [← Int.cast_abs]; exact_mod_cast hvZb k r
  set m := Fintype.card ρ
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin T), ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < k), v (σ j)‖ ≤ (m : ℝ) * Δ := by
    rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
    · refine ⟨1, fun k _ _ => ?_⟩
      have hv0 : ∀ j, v j = 0 := by
        intro j; have := hvnorm j; rw [hΔ] at this; simpa using this
      simp [hv0]; positivity
    · have hdim : Module.finrank ℝ (ρ → ℝ) = m := Module.finrank_fintype_fun_eq_card ℝ
      have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      obtain ⟨σ, hσ⟩ := IPProximity.Eisenbrand.steinitz hdim (fun k => (Δ : ℝ)⁻¹ • v k)
        (by rw [← Finset.smul_sum, hvsum, smul_zero])
        (by
          intro k; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr]
          rw [inv_mul_le_iff₀ hΔr, mul_one]; exact hvnorm k)
      refine ⟨σ, fun k h1 h2 => ?_⟩
      have := hσ k h1 h2
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr,
        inv_mul_le_iff₀ hΔr] at this
      linarith
  set p : Fin T → ρ → ℤ := fun k r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), vZ (σ i) r
  have hpb : ∀ k r, |p k r| ≤ ((m * Δ : ℕ) : ℤ) := by
    intro k r
    have h := hσ (k.val + 1) (by omega) (by omega)
    have hf : Finset.univ.filter (fun j : Fin T => (j : ℕ) < k.val + 1) =
        Finset.univ.filter (fun i : Fin T => i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hf] at h
    set F : ρ → ℝ := ∑ j ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), v (σ j) with hF
    have h2 : ‖F r‖ ≤ (m : ℝ) * Δ := (norm_le_pi_norm F r).trans h
    rw [hF] at h2
    rw [Finset.sum_apply, Real.norm_eq_abs] at h2
    simp only [v] at h2
    rw [← Int.cast_sum, ← Int.cast_abs] at h2
    apply (Int.cast_le (R := ℝ)).mp
    calc _ ≤ (m : ℝ) * Δ := h2
      _ = _ := by push_cast; ring
  set Bd : ℤ := ((m * Δ : ℕ) : ℤ)
  set box : Finset (ρ → ℤ) := Fintype.piFinset (fun _ : ρ => Finset.Icc (-Bd) Bd)
  have hbox : box.card = (2 * m * Δ + 1) ^ m := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    congr 1
    simp only [Bd]; push_cast
    have : (↑m * ↑Δ + 1 - -(↑m * ↑Δ) : ℤ) = ((2 * m * Δ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcard : box.card < (Finset.univ : Finset (Fin T)).card := by
    rw [hbox, Finset.card_univ, Fintype.card_fin]; exact hlt
  have hmaps : Set.MapsTo p (Finset.univ : Finset (Fin T)) box := by
    intro k _
    simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    intro r; have := hpb k r; rw [abs_le] at this; exact this
  obtain ⟨k1, -, k2, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hT0 : 0 < T := by
    have : 0 < (2 * m * Δ + 1) ^ m := by positivity
    omega
  obtain ⟨a, b, hab, hpab⟩ : ∃ a b : Fin T, a < b ∧ p a = p b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k1, k2, h, heq⟩
    · exact ⟨k2, k1, h, heq.symm⟩
  set W := Finset.univ.filter (fun i : Fin T => a < i ∧ i ≤ b)
  have hWsum : ∀ r, ∑ i ∈ W, vZ (σ i) r = 0 := by
    intro r
    have hu : Finset.univ.filter (fun i : Fin T => i ≤ b) =
        Finset.univ.filter (fun i : Fin T => i ≤ a) ∪ W := by
      ext i; simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def]; have := Fin.lt_def.mp hab; omega
    have hd : Disjoint (Finset.univ.filter (fun i : Fin T => i ≤ a)) W := by
      rw [Finset.disjoint_left]; intro i hi hi'
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hi hi'
      omega
    have h1 : p b r = p a r + ∑ i ∈ W, vZ (σ i) r := by
      simp only [p]; rw [hu, Finset.sum_union hd]
    rw [hpab] at h1; linarith
  set φ : Fin T → τ := fun i => (e (σ i)).1
  set cnt : τ → ℕ := fun j => (W.filter (fun i => φ i = j)).card
  have hfull : ∀ j, (Finset.univ.filter (fun i : Fin T => φ i = j)).card = (x j).natAbs := by
    intro j
    rw [← Fintype.card_subtype]
    have e1 : {i : Fin T // φ i = j} ≃ {s : S // s.1 = j} :=
      Equiv.subtypeEquiv ((σ.trans e)) (fun i => by simp [φ])
    rw [Fintype.card_congr (e1.trans (Equiv.sigmaSubtype j)), Fintype.card_fin]
  have hcnt_le : ∀ j, cnt j ≤ (x j).natAbs := by
    intro j; rw [← hfull j]
    apply Finset.card_le_card; intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  set y : τ → ℤ := fun j => sg j * (cnt j : ℤ)
  have hyker : A *ᵥ y = 0 := by
    funext r
    simp only [mulVec, dotProduct, y, Pi.zero_apply]
    rw [← hWsum r, ← Finset.sum_fiberwise W φ (fun i => vZ (σ i) r)]
    apply Finset.sum_congr rfl; intro j _
    have : ∀ i ∈ W.filter (fun i => φ i = j), vZ (σ i) r = A r j * sg j := by
      intro i hi; simp only [Finset.mem_filter] at hi; simp only [vZ]; rw [← hi.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; simp only [cnt]; ring
  have hyconf : Conformal y x := by
    rw [conf_iff']; intro j
    have hc := hcnt_le j
    simp only [y, sg]
    rcases Int.sign_trichotomy (x j) with h | h | h <;> rw [h]
    · have : 0 < x j := Int.sign_eq_one_iff_pos.mp h
      left; constructor <;> omega
    · have : x j = 0 := Int.sign_eq_zero_iff_zero.mp h
      simp [this]
    · have : x j < 0 := Int.sign_eq_neg_one_iff_neg.mp h
      right; constructor <;> omega
  have hy0 : y ≠ 0 := by
    intro h0
    have hbW : b ∈ W := by simp [W, hab]
    have hpos : 1 ≤ cnt (φ b) := by
      apply Finset.card_pos.mpr; exact ⟨b, by simp [hbW]⟩
    have hx0 : x (φ b) ≠ 0 := by have := hcnt_le (φ b); omega
    have := congrFun h0 (φ b)
    simp only [y, sg, Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hx0 (Int.sign_eq_zero_iff_zero.mp h)
    · omega
  have hyx : y ≠ x := by
    intro hyx
    set z : Fin T := ⟨0, hT0⟩
    have hzW : z ∉ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, z]; omega
    have hlt2 : cnt (φ z) < (x (φ z)).natAbs := by
      rw [← hfull (φ z)]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨z, by simp, by simp [hzW]⟩
      · intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have := congrFun hyx (φ z)
    simp only [y, sg] at this
    have h2 := Int.sign_mul_natAbs (x (φ z))
    rcases Int.sign_trichotomy (x (φ z)) with h | h | h <;> rw [h] at this h2 <;> omega
  exact hyx (hmin y hyker hyconf hy0)
end MB
end FourBlockIP350.NF.Gen

namespace FourBlockIP350.NF
open FourBlockIP350.Main Matrix FourBlockIP350.NF.Gen
open scoped BigOperators
namespace L1
variable {K n : ℕ}
def emb (i : Fin n) (h : Fin K → ℤ) : LocalCol K n → ℤ :=
  fun j => if j.1 = i then h j.2 else 0
theorem mulVec_some (Q : NFold K n) (i : Fin n) (r : Fin K) (g : LocalCol K n → ℤ) :
    Q.matrix.mulVec g (some i, r) = (Q.D i).mulVec (fun c => g (i, c)) r := by
  simp only [mulVec, dotProduct, NFold.matrix]
  rw [Fintype.sum_prod_type]
  simp [ite_mul, Finset.sum_ite_eq]
theorem mulVec_none (Q : NFold K n) (r : Fin K) (g : LocalCol K n → ℤ) :
    Q.matrix.mulVec g (none, r) = ∑ i, (Q.B i).mulVec (fun c => g (i, c)) r := by
  simp only [mulVec, dotProduct, NFold.matrix]
  rw [Fintype.sum_prod_type]
theorem emb_some (Q : NFold K n) (i i' : Fin n) (h : Fin K → ℤ) (r : Fin K) :
    Q.matrix.mulVec (emb i h) (some i', r) = if i' = i then (Q.D i).mulVec h r else 0 := by
  rw [mulVec_some]
  by_cases hi : i' = i
  · subst hi; simp [emb]
  · simp [emb, hi, mulVec, dotProduct]
theorem emb_none (Q : NFold K n) (i : Fin n) (h : Fin K → ℤ) (r : Fin K) :
    Q.matrix.mulVec (emb i h) (none, r) = (Q.B i).mulVec h r := by
  rw [mulVec_none, Finset.sum_eq_single i]
  · simp [emb]
  · intro b _ hb; simp [emb, hb, mulVec, dotProduct]
  · simp
theorem emb_sum (i : Fin n) (l : List (Fin K → ℤ)) : (l.map (emb i)).sum = emb i l.sum := by
  induction l with
  | nil => funext j; simp [emb]
  | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.sum_cons]
      funext j; simp only [emb, Pi.add_apply]; split_ifs <;> simp
theorem abs_mulVec_le (M : Matrix (Fin K) (Fin K) ℤ) (Δ : ℕ) (hM : ∀ a b, |M a b| ≤ (Δ : ℤ))
    (h : Fin K → ℤ) (r : Fin K) : |M.mulVec h r| ≤ (Δ : ℤ) * ∑ c, |h c| := by
  simp only [mulVec, dotProduct]
  calc |∑ c, M r c * h c| ≤ ∑ c, |M r c * h c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, (Δ : ℤ) * |h c| := by
        apply Finset.sum_le_sum; intro c _; rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hM r c) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]
theorem sum_flatMap' {α β : Type} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem list_sum_apply' {α β : Type} [AddCommMonoid β] (l : List (α → β)) (j : α) :
    l.sum j = (l.map (fun f => f j)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]
end L1
open L1 in
theorem graver_l1_aux {K n Δ : ℕ} (Q : NFold K n) (hQ : Q.Bounded Δ) (g : LocalCol K n → ℤ)
    (hg : Q.matrix.mulVec g = 0) (hne : g ≠ 0)
    (hmin : ∀ h : LocalCol K n → ℤ, h ≠ 0 → Q.matrix.mulVec h = 0 → Conformal h g → h = g) :
    l1 g ≤ graverBound K Δ := by
  classical
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; exact absurd (funext fun j => j.2.elim0) hne
  set U : ℕ := (2 * K * Δ + 1) ^ K with hU
  set gi : Fin n → Fin K → ℤ := fun i c => g (i, c)
  have hDi : ∀ i, (Q.D i).mulVec (gi i) = 0 := by
    intro i; funext r; rw [← mulVec_some]; simp [hg]
  have hDb : ∀ i a b, |Q.D i a b| ≤ (Δ : ℤ) := fun i a b => (hQ i a b).2
  have hBb : ∀ i a b, |Q.B i a b| ≤ (Δ : ℤ) := fun i a b => (hQ i a b).1
  have hpieces : ∀ i, ∃ ps : List (Fin K → ℤ), (∀ p ∈ ps, (Q.D i).mulVec p = 0 ∧
      Conformal p (gi i) ∧ p ≠ 0 ∧ ∑ c, |p c| ≤ (U : ℤ)) ∧ ps.sum = gi i := by
    intro i
    obtain ⟨ps, hps, hsum⟩ := decomp_min (Q.D i) (gi i) (hDi i)
    refine ⟨ps, fun p hp => ?_, hsum⟩
    obtain ⟨h1, h2, h3, h4⟩ := hps p hp
    refine ⟨h1, h2, h3, ?_⟩
    have hb := minimal_bound (Q.D i) Δ (hDb i) p h1 (fun y hy hc hy0 => h4 y hy0 hy hc)
    simp only [Fintype.card_fin] at hb
    have : ∑ c, |p c| = ((∑ c, (p c).natAbs : ℕ) : ℤ) := by
      simp
    rw [this]; exact_mod_cast hb
  choose ps hps hpsum using hpieces
  set Ls : List (LocalCol K n → ℤ) := (List.finRange n).flatMap (fun i => (ps i).map (emb i))
  have hmem : ∀ x ∈ Ls, ∃ i, ∃ p ∈ ps i, x = emb i p := by
    intro x hx
    simp only [Ls, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨i, -, p, hp, rfl⟩ := hx; exact ⟨i, p, hp, rfl⟩
  have hLsum : Ls.sum = g := by
    simp only [Ls, sum_flatMap', emb_sum, hpsum]
    funext j
    rw [list_sum_apply']
    simp only [List.map_map]
    rw [show (List.map ((fun f => f j) ∘ fun a => emb a (gi a)) (List.finRange n)).sum =
      ((List.finRange n).map (fun i => emb i (gi i) j)).sum from rfl]
    rw [← Fin.sum_univ_def (fun i => (emb i (gi i)) j)]
    rw [Finset.sum_eq_single j.1]
    · simp [emb, gi]
    · intro b _ hb; simp [emb, Ne.symm hb]
    · simp
  set T := Ls.length
  set P : Fin T → LocalCol K n → ℤ := fun t => Ls.get t
  have hPmem : ∀ t, P t ∈ Ls := fun t => List.get_mem _ _
  have hPsum : ∑ t, P t = g := by simp only [P]; rw [← List.sum_ofFn, List.ofFn_get, hLsum]
  have hPconf : ∀ t, Conformal (P t) g := by
    intro t; obtain ⟨i, p, hp, he⟩ := hmem _ (hPmem t)
    rw [he]; have hc := (hps i p hp).2.1
    rw [conf_iff'] at hc ⊢; intro j
    simp only [emb]; split_ifs with h
    · have := hc j.2; subst h; exact this
    · omega
  have hPne : ∀ t, P t ≠ 0 := by
    intro t h0; obtain ⟨i, p, hp, he⟩ := hmem _ (hPmem t)
    apply (hps i p hp).2.2.1; funext c
    have := congrFun h0 (i, c); rw [he] at this; simpa [emb] using this
  have hPloc : ∀ t i r, Q.matrix.mulVec (P t) (some i, r) = 0 := by
    intro t i' r; obtain ⟨i, p, hp, he⟩ := hmem _ (hPmem t)
    rw [he, emb_some]; split_ifs
    · rw [(hps i p hp).1]; rfl
    · rfl
  have hPl1 : ∀ t, l1 (P t) ≤ (U : ℤ) := by
    intro t; obtain ⟨i, p, hp, he⟩ := hmem _ (hPmem t)
    have h4 := (hps i p hp).2.2.2
    rw [he]; unfold l1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simpa [emb] using h4
    · intro b _ hb; simp [emb, hb]
    · simp
  set L : ℕ := K * Δ * g1 K Δ
  set vZ : Fin T → Fin K → ℤ := fun t r => Q.matrix.mulVec (P t) (none, r)
  have hvb : ∀ t r, |vZ t r| ≤ (L : ℤ) := by
    intro t r; obtain ⟨i, p, hp, he⟩ := hmem _ (hPmem t)
    simp only [vZ]; rw [he, emb_none]
    refine (abs_mulVec_le _ Δ (hBb i) p r).trans ?_
    have h4 := (hps i p hp).2.2.2
    have hUg : (U : ℤ) ≤ (g1 K Δ : ℤ) := by
      simp only [g1, hU]; push_cast
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hK)
    have : (Δ : ℤ) * ∑ c, |p c| ≤ (Δ : ℤ) * g1 K Δ :=
      mul_le_mul_of_nonneg_left (h4.trans hUg) (by positivity)
    refine this.trans ?_
    simp only [L]; push_cast
    have : (0 : ℤ) ≤ Δ * g1 K Δ := by positivity
    nlinarith [show (1 : ℤ) ≤ K by exact_mod_cast hK]
  have hvs : ∀ r, ∑ t, vZ t r = 0 := by
    intro r; simp only [vZ]
    have := congrFun (Matrix.mulVec_sum Q.matrix Finset.univ P) (none, r)
    rw [Finset.sum_apply] at this
    rw [← this, hPsum, hg]; rfl
  have hTle : T ≤ (2 * K * L + 1) ^ K := by
    by_contra hlt; push Not at hlt
    have hlt' : (2 * Fintype.card (Fin K) * L + 1) ^ Fintype.card (Fin K) < T := by
      simpa using hlt
    obtain ⟨W, ⟨t1, ht1, -⟩, ⟨t0, ht0⟩, hW⟩ := zero_subsum T L vZ hvb hvs hlt'
    obtain ⟨hc, hnz, hnx⟩ := subsum_conf P g hPconf hPsum W
    set y := ∑ t ∈ W, P t
    have hy : Q.matrix.mulVec y = 0 := by
      funext ⟨o, r⟩
      simp only [y]
      rw [Matrix.mulVec_sum, Finset.sum_apply]
      cases o with
      | none => exact hW r
      | some i => simp [hPloc]
    exact hnx t0 ht0 (hPne t0) (hmin y (hnz t1 ht1 (hPne t1)) hy hc)
  have hl1sum : l1 g ≤ ∑ t, l1 (P t) := by
    rw [← hPsum]; unfold l1
    calc ∑ j, |(∑ t, P t) j| ≤ ∑ j, ∑ t, |P t j| := by
          apply Finset.sum_le_sum; intro j _; rw [Finset.sum_apply]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_comm
  calc l1 g ≤ ∑ t, l1 (P t) := hl1sum
    _ ≤ ∑ _t : Fin T, (U : ℤ) := Finset.sum_le_sum (fun t _ => hPl1 t)
    _ = (T : ℤ) * U := by simp
    _ ≤ ((2 * K * L + 1) ^ K : ℕ) * (g1 K Δ : ℤ) := by
        apply mul_le_mul (by exact_mod_cast hTle) _ (by positivity) (by positivity)
        simp only [g1, hU]; push_cast
        exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hK)
    _ = graverBound K Δ := by simp [graverBound, L]
end FourBlockIP350.NF

open FourBlockIP350.Main FourBlockIP350.NF in
theorem solution {K n Δ : ℕ} (Q : NFold K n) (hQ : Q.Bounded Δ) (g : LocalCol K n → ℤ)
    (hg : Q.matrix.mulVec g = 0) (hne : g ≠ 0)
    (hmin : ∀ h : LocalCol K n → ℤ, h ≠ 0 → Q.matrix.mulVec h = 0 → Conformal h g → h = g) :
    l1 g ≤ graverBound K Δ := FourBlockIP350.NF.graver_l1_aux Q hQ g hg hne hmin
