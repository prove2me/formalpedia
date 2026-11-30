-- Prove2me | solution 1 for SubspaceTheorem.p_adic_subspace_theorem
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-27T07:19:42.680484+00:00
-- url     : https://prove2.me/submissions/a1e348da-8db1-4995-a1c3-1ada578fa9d0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Theorems.hex_8e.hex_9e.Thm_SubspaceTheorem_p_adic_subspace_theorem_fixed_weights

set_option autoImplicit false

/-!
Reduction of `SubspaceTheorem.p_adic_subspace_theorem` to
`SubspaceTheorem.p_adic_subspace_theorem_fixed_weights`:
determinant-1 normalization, finite-height cutoff, and finite rational-exponent box covering.
-/

private lemma natAbs_cast_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.natAbs_negSucc, Int.cast_negSucc, abs_of_neg (neg_lt_zero.mpr (by positivity))]
    push_cast
    ring

private lemma span_singleton_ne_top {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℚ) :
    Submodule.span ℚ ({v} : Set (Fin n → ℚ)) ≠ ⊤ := by
  intro htop
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have h0 : Pi.single i0 (1 : ℚ) ∈ Submodule.span ℚ ({v} : Set (Fin n → ℚ)) := by
    rw [htop]; trivial
  have h1 : Pi.single i1 (1 : ℚ) ∈ Submodule.span ℚ ({v} : Set (Fin n → ℚ)) := by
    rw [htop]; trivial
  rw [Submodule.mem_span_singleton] at h0 h1
  obtain ⟨c0, hc0⟩ := h0
  obtain ⟨c1, hc1⟩ := h1
  have hv0 : c0 * v i0 = 1 := by
    have := congr_fun hc0 i0
    simpa [Pi.single_apply] using this
  have hv1 : c1 * v i0 = 0 := by
    have := congr_fun hc1 i0
    simpa [Pi.single_apply, hi01.symm] using this
  have hv2 : c1 * v i1 = 1 := by
    have := congr_fun hc1 i1
    simpa [Pi.single_apply] using this
  have hv0_ne : v i0 ≠ 0 := fun h => by simp [h] at hv0
  have hc1_eq : c1 = 0 := (mul_eq_zero.mp hv1).resolve_right hv0_ne
  simp [hc1_eq] at hv2

private lemma isAlgebraic_det {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsAlgebraic ℚ (M i j)) :
    IsAlgebraic ℚ M.det := by
  rw [isAlgebraic_iff_isIntegral, Matrix.det_apply]
  refine IsIntegral.sum _ fun σ _ => ?_
  refine IsIntegral.zsmul ?_ _
  refine IsIntegral.prod _ fun i _ => ?_
  exact isAlgebraic_iff_isIntegral.mp (hM (σ i) i)

private lemma mulVec_updateRow_smul {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (r0 : Fin n) (c : K) (v : Fin n → K) (i : Fin n) :
    (M.updateRow r0 (c • M r0)).mulVec v i =
      if i = r0 then c * M.mulVec v r0 else M.mulVec v i := by
  split_ifs with h
  · subst h
    simp [Matrix.mulVec, dotProduct, Matrix.updateRow_self, Finset.mul_sum, mul_assoc]
  · simp [Matrix.mulVec, dotProduct, Matrix.updateRow_ne h]

private lemma padic_norm_int_le_one (p : ℕ) [Fact p.Prime] (z : ℤ) :
    ‖(z : ℚ_[p])‖ ≤ 1 := by
  rw [← Rat.cast_intCast (α := ℚ_[p]) z, Padic.eq_padicNorm]
  exact_mod_cast padicNorm.of_int z

private lemma prod_abs_mulVec_updateRow {n : ℕ} (hn : 0 < n)
    (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (v : Fin n → ℝ) :
    (∏ i : Fin n, |(L.updateRow ⟨0, hn⟩ (c • L ⟨0, hn⟩)).mulVec v i|) =
      |c| * (∏ i : Fin n, |L.mulVec v i|) := by
  have hterm : ∀ i : Fin n,
      |(L.updateRow ⟨0, hn⟩ (c • L ⟨0, hn⟩)).mulVec v i| =
        (if i = ⟨0, hn⟩ then |c| else 1) * |L.mulVec v i| := by
    intro i
    rw [mulVec_updateRow_smul]
    split_ifs with h
    · rw [h, abs_mul]
    · rw [one_mul]
  simp_rw [hterm, Finset.prod_mul_distrib]
  congr 1
  simp [Finset.prod_ite_eq']

private lemma prod_norm_mulVec_updateRow {n : ℕ} (hn : 0 < n) (p : ℕ) [Fact p.Prime]
    (L : Matrix (Fin n) (Fin n) ℚ_[p]) (c : ℚ_[p]) (v : Fin n → ℚ_[p]) :
    (∏ i : Fin n, ‖(L.updateRow ⟨0, hn⟩ (c • L ⟨0, hn⟩)).mulVec v i‖) =
      ‖c‖ * (∏ i : Fin n, ‖L.mulVec v i‖) := by
  have hterm : ∀ i : Fin n,
      ‖(L.updateRow ⟨0, hn⟩ (c • L ⟨0, hn⟩)).mulVec v i‖ =
        (if i = ⟨0, hn⟩ then ‖c‖ else 1) * ‖L.mulVec v i‖ := by
    intro i
    rw [mulVec_updateRow_smul]
    split_ifs with h
    · rw [h, norm_mul]
    · rw [one_mul]
  simp_rw [hterm, Finset.prod_mul_distrib]
  congr 1
  simp [Finset.prod_ite_eq']

private lemma exists_least_grid_exp {B : ℝ} {Kmin Kmax : ℤ} (hK : Kmin ≤ Kmax)
    {θ : ℚ} {v : ℝ} (hv_gt : B ^ ((Kmin : ℝ) * (θ : ℝ)) < v)
    (hv_le : v ≤ B ^ ((Kmax : ℝ) * (θ : ℝ))) :
    ∃ j ∈ Finset.Icc Kmin Kmax,
      v ≤ B ^ ((j : ℝ) * (θ : ℝ)) ∧ B ^ (((j - 1 : ℤ) : ℝ) * (θ : ℝ)) < v := by
  have hS : (Finset.Icc Kmin Kmax).filter (fun j : ℤ => v ≤ B ^ ((j : ℝ) * (θ : ℝ))) |>.Nonempty :=
    ⟨Kmax, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hK, le_rfl⟩, hv_le⟩⟩
  let j := ((Finset.Icc Kmin Kmax).filter (fun j : ℤ => v ≤ B ^ ((j : ℝ) * (θ : ℝ)))).min' hS
  have hj_mem := Finset.min'_mem _ hS
  rw [Finset.mem_filter, Finset.mem_Icc] at hj_mem
  refine ⟨j, Finset.mem_Icc.mpr hj_mem.1, hj_mem.2, ?_⟩
  have hj_ne : j ≠ Kmin := by
    intro heq
    have hcontr : B ^ ((Kmin : ℝ) * (θ : ℝ)) < B ^ ((Kmin : ℝ) * (θ : ℝ)) :=
      lt_of_lt_of_le hv_gt (heq ▸ hj_mem.2)
    exact lt_irrefl _ hcontr
  have hj_prev_mem : j - 1 ∈ Finset.Icc Kmin Kmax := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hj_prev_not : j - 1 ∉ (Finset.Icc Kmin Kmax).filter (fun k : ℤ => v ≤ B ^ ((k : ℝ) * (θ : ℝ))) := by
    intro hmem
    have hle := Finset.min'_le _ _ hmem
    change j ≤ j - 1 at hle
    omega
  rw [Finset.mem_filter] at hj_prev_not
  push Not at hj_prev_not
  exact hj_prev_not hj_prev_mem

theorem solution
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det ≠ 0)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        (∏ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i|) *
          (∏ p : {p : ℕ // p ∈ S},
            haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
            ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) <
          ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) ^ (-δ) →
        ∃ V ∈ T, (fun j => (x j : ℚ)) ∈ V := by
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let r0 : Fin n := ⟨0, hn_pos⟩
  -- 1. Normalize determinants to 1
  let L_inf' : Matrix (Fin n) (Fin n) ℝ := L_inf.updateRow r0 (L_inf.det⁻¹ • L_inf r0)
  have hL_inf'_alg : ∀ i j, IsAlgebraic ℚ (L_inf' i j) := by
    intro i j
    by_cases hi : i = r0
    · subst hi
      simp only [L_inf', Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
      rw [isAlgebraic_iff_isIntegral]
      exact (isAlgebraic_iff_isIntegral.mp (isAlgebraic_det L_inf hL_inf_alg).inv).mul
        (isAlgebraic_iff_isIntegral.mp (hL_inf_alg r0 j))
    · simp only [L_inf', Matrix.updateRow_ne hi]
      exact hL_inf_alg i j
  have hL_inf'_det : L_inf'.det = 1 := by
    dsimp [L_inf']
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ hL_inf_det]
  let L_p' : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p] :=
    fun p _ => (L_p p).updateRow r0 ((L_p p).det⁻¹ • L_p p r0)
  have hL_p'_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p' p i j) := by
    intro p _ hpS i j
    by_cases hi : i = r0
    · subst hi
      simp only [L_p', Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
      rw [isAlgebraic_iff_isIntegral]
      exact (isAlgebraic_iff_isIntegral.mp (isAlgebraic_det (L_p p) (hL_p_alg p hpS)).inv).mul
        (isAlgebraic_iff_isIntegral.mp (hL_p_alg p hpS r0 j))
    · simp only [L_p', Matrix.updateRow_ne hi]
      exact hL_p_alg p hpS i j
  have hL_p'_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p' p).det = 1 := by
    intro p _ hpS
    dsimp [L_p']
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ (hL_p_det p hpS)]
  -- 2. Scaling constant C_det > 0 and individual form upper bounds
  let C_det : ℝ := |L_inf.det⁻¹| * ∏ p : {p : ℕ // p ∈ S},
    haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    ‖(L_p p.1).det⁻¹‖
  have hC_det_pos : 0 < C_det := by
    dsimp [C_det]
    refine mul_pos (abs_pos.mpr (inv_ne_zero hL_inf_det)) ?_
    refine Finset.prod_pos fun p _ => ?_
    have : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    exact norm_pos_iff.mpr (inv_ne_zero (hL_p_det p.1 p.2))
  let C_inf : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : Fin n, |L_inf' i j|)
  let C_padic : ℝ :=
    if hS_ne : S.Nonempty then
      S.attach.sup' (Finset.attach_nonempty_iff.mpr hS_ne) (fun p =>
        haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : Fin n, ‖L_p' p.1 i j‖))
    else 0
  obtain ⟨B_det, hB_det⟩ : ∃ B : ℕ, 2 ≤ B ∧ C_det < (B : ℝ) ^ (δ / 2) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (C_det ^ (2 / δ))
    refine ⟨max 2 N, le_max_left 2 N, ?_⟩
    have hB_pos : (0 : ℝ) < (max 2 N : ℕ) := by positivity
    have hBN : C_det ^ (2 / δ) < (max 2 N : ℕ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_right 2 N)
    calc C_det = (C_det ^ (2 / δ)) ^ (δ / 2) := by
          rw [← Real.rpow_mul hC_det_pos.le]
          have : (2 / δ) * (δ / 2) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ < ((max 2 N : ℕ) : ℝ) ^ (δ / 2) :=
          Real.rpow_lt_rpow (by positivity) hBN (half_pos hδ)
  obtain ⟨B_bnd, hB_bnd⟩ := exists_nat_gt (max C_inf C_padic)
  let B0 : ℕ := max B_det B_bnd
  have hB0_ge2 : 2 ≤ B0 := le_trans hB_det.1 (le_max_left _ _)
  have hB0_det : C_det < (B0 : ℝ) ^ (δ / 2) := by
    refine lt_of_lt_of_le hB_det.2 ?_
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast le_max_left B_det B_bnd) (half_pos hδ).le
  have hB0_inf : C_inf ≤ B0 :=
    le_trans (le_max_left _ _) (le_trans hB_bnd.le (by exact_mod_cast le_max_right B_det B_bnd))
  have hB0_padic : C_padic ≤ B0 :=
    le_trans (le_max_right _ _) (le_trans hB_bnd.le (by exact_mod_cast le_max_right B_det B_bnd))
  -- 3. Finite set of small-norm vectors
  let Small : Set (Fin n → ℤ) :=
    {x : Fin n → ℤ | x ≠ 0 ∧ Finset.univ.sup (fun i => (x i).natAbs) < B0}
  have hSmall_fin : Small.Finite := by
    have hbox : ({x : Fin n → ℤ | ∀ i : Fin n, x i ∈ Set.Icc (-(B0 : ℤ)) (B0 : ℤ)}).Finite :=
      Set.Finite.pi' fun _ => Set.finite_Icc _ _
    refine hbox.subset ?_
    intro x hx i
    rw [Set.mem_Icc]
    have hle : (x i).natAbs ≤ B0 :=
      le_trans (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)) hx.2.le
    exact ⟨by omega, by omega⟩
  let T_small : Finset (Submodule ℚ (Fin n → ℚ)) :=
    hSmall_fin.toFinset.image (fun x => Submodule.span ℚ {fun j => (x j : ℚ)})
  have hT_small_prop : ∀ V ∈ T_small, V ≠ ⊤ := by
    intro V hV
    rw [Finset.mem_image] at hV
    obtain ⟨x, _, rfl⟩ := hV
    exact span_singleton_ne_top hn _
  -- 4. Rational exponent grid parameters
  obtain ⟨δ0, hδ0_pos, hδ0_le⟩ := exists_rat_btwn (half_pos hδ)
  have hδ0_q : (0 : ℚ) < δ0 := by exact_mod_cast hδ0_pos
  let m : ℕ := n + n * S.card
  have hm_pos : 0 < m := by omega
  let θ : ℚ := δ0 / (2 * m)
  have hθ_pos : 0 < θ := div_pos hδ0_q (by exact_mod_cast (show 0 < 2 * m by omega))
  let Kmax : ℤ := ⌈(2 : ℚ) / θ⌉
  have hKmax_pos : 0 < Kmax := Int.lt_ceil.mpr (by simp only [Int.cast_zero]; positivity)
  have hKmax_ge2 : (2 : ℚ) ≤ Kmax * θ := by
    have hle : (2 : ℚ) / θ ≤ Kmax := Int.le_ceil _
    exact (div_le_iff₀ hθ_pos).mp hle
  let Kmin : ℤ := -((m : ℤ) * Kmax) - ⌈(δ0 / 2) / θ⌉ - 1
  have hKmin_le : Kmin ≤ Kmax := by
    have hceil0 : 0 ≤ ⌈(δ0 / 2) / θ⌉ :=
      Int.ceil_nonneg (div_nonneg (half_pos hδ0_q).le hθ_pos.le)
    have hmk : 0 ≤ (m : ℤ) * Kmax := mul_nonneg (Int.natCast_nonneg m) hKmax_pos.le
    dsimp [Kmin]; omega
  have hKmin_sum : (Kmin : ℚ) * θ + ((m : ℚ) - 1) * ((Kmax : ℚ) * θ) ≤ -(δ0 / 2) := by
    have h1 : (δ0 / 2) / θ ≤ ⌈(δ0 / 2) / θ⌉ := Int.le_ceil _
    have h2 : δ0 / 2 ≤ (⌈(δ0 / 2) / θ⌉ : ℚ) * θ := (div_le_iff₀ hθ_pos).mp h1
    have hKmax_nonneg : 0 ≤ (Kmax : ℚ) * θ := mul_nonneg (by exact_mod_cast hKmax_pos.le) hθ_pos.le
    have hceil_cast : ((Kmin : ℤ) : ℚ) = -((m : ℚ) * (Kmax : ℚ)) - (⌈(δ0 / 2) / θ⌉ : ℚ) - 1 := by
      dsimp [Kmin]; push_cast; ring
    rw [hceil_cast]
    calc (-((m : ℚ) * (Kmax : ℚ)) - (⌈(δ0 / 2) / θ⌉ : ℚ) - 1) * θ + ((m : ℚ) - 1) * ((Kmax : ℚ) * θ)
        = -((Kmax : ℚ) * θ) - (⌈(δ0 / 2) / θ⌉ : ℚ) * θ - θ := by ring
      _ ≤ 0 - (δ0 / 2) - 0 := by linarith
      _ = -(δ0 / 2) := by ring
  let I := Finset.Icc Kmin Kmax
  let GridElem := (Fin n → ↥I) × ({p : ℕ // p ∈ S} → Fin n → ↥I)
  let Grid : Finset GridElem :=
    Finset.univ.filter fun g : GridElem =>
      (∑ i : Fin n, (g.1 i).1 * θ) + (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, (g.2 p i).1 * θ) ≤ -(δ0 / 2)
  have hgrid_sum_eq : ∀ g : GridElem,
      (∑ p ∈ S, ∑ i : Fin n, (if hp : p ∈ S then (g.2 ⟨p, hp⟩ i).1 * θ else 0)) =
        ∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, (g.2 p i).1 * θ := by
    intro g
    rw [← Finset.sum_attach S (fun p => ∑ i : Fin n, (if hp : p ∈ S then (g.2 ⟨p, hp⟩ i).1 * θ else 0))]
    rw [← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    simp [p.2]
  have hex_T : ∀ g : GridElem, ∃ T_g : Finset (Submodule ℚ (Fin n → ℚ)),
      g ∈ Grid →
        (∀ V ∈ T_g, V ≠ ⊤) ∧
        ∀ x : Fin n → ℤ, x ≠ 0 →
          (∀ i : Fin n, |L_inf'.mulVec (fun j => (x j : ℝ)) i| ≤
            ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) ^ (((g.1 i).1 * θ : ℚ) : ℝ)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ i : Fin n, ‖(L_p' p).mulVec (fun j => (x j : ℚ_[p])) i‖ ≤
              ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) ^ (((g.2 ⟨p, hp⟩ i).1 * θ : ℚ) : ℝ)) →
          ∃ V ∈ T_g, (fun j => (x j : ℚ)) ∈ V := by
    intro g
    by_cases hg : g ∈ Grid
    · have hg_cond := (Finset.mem_filter.mp hg).2
      have hsum_g : (∑ i : Fin n, (g.1 i).1 * θ) +
          (∑ p ∈ S, ∑ i : Fin n, (if hp : p ∈ S then (g.2 ⟨p, hp⟩ i).1 * θ else 0)) ≤ -(δ0 / 2) := by
        rw [hgrid_sum_eq g]; exact hg_cond
      obtain ⟨T_g, hT_g1, hT_g2⟩ := SubspaceTheorem.p_adic_subspace_theorem_fixed_weights
        n hn S hS L_inf' hL_inf'_alg hL_inf'_det L_p' hL_p'_alg hL_p'_det
        (fun i => (g.1 i).1 * θ)
        (fun p i => if hp : p ∈ S then (g.2 ⟨p, hp⟩ i).1 * θ else 0)
        (δ0 / 2) (half_pos hδ0_q) hsum_g
      refine ⟨T_g, fun _ => ⟨hT_g1, fun x hx0 hinf hp_bd => hT_g2 x hx0 hinf fun p hp i => ?_⟩⟩
      simpa [hp] using hp_bd p hp i
    · exact ⟨∅, fun h => absurd h hg⟩
  choose T_of hT_of_spec using hex_T
  refine ⟨T_small ∪ Grid.biUnion T_of, ?_, ?_⟩
  · intro V hV
    rw [Finset.mem_union] at hV
    rcases hV with hV | hV
    · exact hT_small_prop V hV
    · rw [Finset.mem_biUnion] at hV
      obtain ⟨g, hg, hVg⟩ := hV
      exact (hT_of_spec g hg).1 V hVg
  · intro x hx0 hineq
    by_cases hsmall : Finset.univ.sup (fun i => (x i).natAbs) < B0
    · refine ⟨Submodule.span ℚ {fun j => (x j : ℚ)}, ?_, ?_⟩
      · rw [Finset.mem_union]
        left
        rw [Finset.mem_image]
        exact ⟨x, hSmall_fin.mem_toFinset.mpr ⟨hx0, hsmall⟩, rfl⟩
      · exact Submodule.subset_span (Set.mem_singleton _)
    · have hB0_le_sup : B0 ≤ Finset.univ.sup (fun i => (x i).natAbs) := Nat.le_of_not_lt hsmall
      let M : ℕ := Finset.univ.sup (fun i => (x i).natAbs)
      have hM_ge2 : 2 ≤ M := le_trans hB0_ge2 hB0_le_sup
      have hM_gt1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
      have hM_pos : (0 : ℝ) < M := by positivity
      -- Normalized product bound < M ^ (-δ0)
      have hprod_norm :
          (∏ i : Fin n, |L_inf'.mulVec (fun j => (x j : ℝ)) i|) *
            (∏ p : {p : ℕ // p ∈ S},
              haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
              ∏ i : Fin n, ‖(L_p' p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) <
            (M : ℝ) ^ (-(δ0 : ℝ)) := by
        have h1 : (∏ i : Fin n, |L_inf'.mulVec (fun j => (x j : ℝ)) i|) =
            |L_inf.det⁻¹| * (∏ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i|) := by
          simpa [L_inf', r0] using prod_abs_mulVec_updateRow hn_pos L_inf L_inf.det⁻¹ (fun j => (x j : ℝ))
        have h2 : (∏ p : {p : ℕ // p ∈ S},
              haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
              ∏ i : Fin n, ‖(L_p' p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) =
            (∏ p : {p : ℕ // p ∈ S},
              haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
              ‖(L_p p.1).det⁻¹‖) *
            (∏ p : {p : ℕ // p ∈ S},
              haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
              ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) := by
          have hterm : ∀ p : {p : ℕ // p ∈ S},
              (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
               ∏ i : Fin n, ‖(L_p' p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) =
              (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
               ‖(L_p p.1).det⁻¹‖) *
              (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
               ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) := by
            rintro ⟨p, hp⟩
            have : Fact p.Prime := ⟨hS p hp⟩
            simpa [L_p', r0] using prod_norm_mulVec_updateRow hn_pos p (L_p p) (L_p p).det⁻¹ (fun j => (x j : ℚ_[p]))
          simp_rw [hterm, Finset.prod_mul_distrib]
        rw [h1, h2]
        have hmul_eq : (|L_inf.det⁻¹| * ∏ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i|) *
            ((∏ p : {p : ℕ // p ∈ S},
                haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
                ‖(L_p p.1).det⁻¹‖) *
              (∏ p : {p : ℕ // p ∈ S},
                haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
                ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖)) =
            C_det * ((∏ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i|) *
              (∏ p : {p : ℕ // p ∈ S},
                haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
                ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖)) := by
          dsimp [C_det]; ring
        rw [hmul_eq]
        have hC_lt_M : C_det < (M : ℝ) ^ (δ / 2) := by
          refine lt_of_lt_of_le hB0_det ?_
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hB0_le_sup) (half_pos hδ).le
        have hstep1 : C_det * ((∏ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i|) *
            (∏ p : {p : ℕ // p ∈ S},
              haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
              ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖)) <
            (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (-δ) := by
          have hmul1 : C_det * _ < C_det * (M : ℝ) ^ (-δ) := mul_lt_mul_of_pos_left hineq hC_det_pos
          have hmul2 : C_det * (M : ℝ) ^ (-δ) < (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (-δ) :=
            mul_lt_mul_of_pos_right hC_lt_M (by positivity)
          exact lt_trans hmul1 hmul2
        have hpow_eq : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (-δ) = (M : ℝ) ^ (-(δ / 2)) := by
          rw [← Real.rpow_add hM_pos]
          congr 1; ring
        have hpow_le : (M : ℝ) ^ (-(δ / 2)) ≤ (M : ℝ) ^ (-(δ0 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith [hδ0_le])
        exact lt_of_lt_of_le (hpow_eq ▸ hstep1) hpow_le
      -- Individual upper bounds ≤ M ^ (Kmax * θ)
      have hM_rpow_Kmax : (M : ℝ) ^ (2 : ℝ) ≤ (M : ℝ) ^ ((Kmax : ℝ) * (θ : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hM_gt1.le
        exact_mod_cast hKmax_ge2
      have hinf_ub : ∀ i : Fin n, |L_inf'.mulVec (fun j => (x j : ℝ)) i| ≤
          (M : ℝ) ^ ((Kmax : ℝ) * (θ : ℝ)) := by
        intro i
        have h1 : |L_inf'.mulVec (fun j => (x j : ℝ)) i| ≤ ∑ j : Fin n, |L_inf' i j| * |(x j : ℝ)| := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.abs_sum_le_sum_abs _ _ |>.trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
        have h2 : ∑ j : Fin n, |L_inf' i j| * |(x j : ℝ)| ≤ (∑ j : Fin n, |L_inf' i j|) * (M : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← natAbs_cast_real]
          exact_mod_cast Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ j)
        have h3 : ∑ j : Fin n, |L_inf' i j| ≤ (M : ℝ) := by
          refine le_trans (Finset.le_sup' (fun k => ∑ j : Fin n, |L_inf' k j|) (Finset.mem_univ i)) ?_
          exact le_trans hB0_inf (by exact_mod_cast hB0_le_sup)
        have h4 : (M : ℝ) * (M : ℝ) = (M : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
        exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_right h3 hM_pos.le).trans (h4 ▸ hM_rpow_Kmax)))
      have hp_ub : ∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ i : Fin n, ‖(L_p' p).mulVec (fun j => (x j : ℚ_[p])) i‖ ≤
            (M : ℝ) ^ ((Kmax : ℝ) * (θ : ℝ)) := by
        intro p hp i
        have : Fact p.Prime := ⟨hS p hp⟩
        have h1 : ‖(L_p' p).mulVec (fun j => (x j : ℚ_[p])) i‖ ≤ ∑ j : Fin n, ‖L_p' p i j‖ * ‖(x j : ℚ_[p])‖ := by
          simp only [Matrix.mulVec, dotProduct]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
        have h2 : ∑ j : Fin n, ‖L_p' p i j‖ * ‖(x j : ℚ_[p])‖ ≤ ∑ j : Fin n, ‖L_p' p i j‖ :=
          Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (norm_nonneg _) (padic_norm_int_le_one p (x j))
        have hS_ne : S.Nonempty := ⟨p, hp⟩
        have h3 : ∑ j : Fin n, ‖L_p' p i j‖ ≤ C_padic := by
          dsimp [C_padic]
          rw [dif_pos hS_ne]
          have hmem : (⟨p, hp⟩ : {q : ℕ // q ∈ S}) ∈ S.attach := Finset.mem_attach _ _
          have hin : ∑ j : Fin n, ‖L_p' p i j‖ ≤
              Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ j : Fin n, ‖L_p' p k j‖) :=
            Finset.le_sup' (fun k => ∑ j : Fin n, ‖L_p' p k j‖) (Finset.mem_univ i)
          exact hin.trans (Finset.le_sup' (fun q : {q : ℕ // q ∈ S} =>
            haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩
            Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ j : Fin n, ‖L_p' q.1 k j‖)) hmem)
        have h4 : C_padic ≤ (M : ℝ) := le_trans hB0_padic (by exact_mod_cast hB0_le_sup)
        have h5 : (M : ℝ) ≤ (M : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          exact le_mul_of_one_le_left hM_pos.le hM_gt1.le
        exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans hM_rpow_Kmax))))
      -- Case split: either some factor ≤ M ^ (Kmin * θ) (Case B), or all > M ^ (Kmin * θ) (Case A)
      by_cases hsmall_factor :
          (∃ i0 : Fin n, |L_inf'.mulVec (fun j => (x j : ℝ)) i0| ≤ (M : ℝ) ^ ((Kmin : ℝ) * (θ : ℝ))) ∨
          (∃ p0 : {p : ℕ // p ∈ S}, ∃ i0 : Fin n,
            haveI : Fact p0.1.Prime := ⟨hS p0.1 p0.2⟩
            ‖(L_p' p0.1).mulVec (fun j => (x j : ℚ_[p0.1])) i0‖ ≤ (M : ℝ) ^ ((Kmin : ℝ) * (θ : ℝ)))
      · have hex_g : ∃ g ∈ Grid,
            (∀ i : Fin n, |L_inf'.mulVec (fun j => (x j : ℝ)) i| ≤
              (M : ℝ) ^ (((g.1 i).1 * θ : ℚ) : ℝ)) ∧
            (∀ (p : ℕ) (hp : p ∈ S),
              haveI : Fact p.Prime := ⟨hS p hp⟩
              ∀ i : Fin n, ‖(L_p' p).mulVec (fun j => (x j : ℚ_[p])) i‖ ≤
                (M : ℝ) ^ (((g.2 ⟨p, hp⟩ i).1 * θ : ℚ) : ℝ)) := by
          have hKmin_mem : Kmin ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hKmin_le⟩
          have hKmax_mem : Kmax ∈ I := Finset.mem_Icc.mpr ⟨hKmin_le, le_rfl⟩
          rcases hsmall_factor with ⟨i0, hi0⟩ | ⟨p0, i0, hp0⟩
          · let g : GridElem :=
              (fun i => if i = i0 then ⟨Kmin, hKmin_mem⟩ else ⟨Kmax, hKmax_mem⟩,
               fun _ _ => ⟨Kmax, hKmax_mem⟩)
            refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, ?_⟩
            · have hsum1 : ∑ i : Fin n, (g.1 i).1 * θ =
                  Kmin * θ + ((n : ℚ) - 1) * (Kmax * θ) := by
                have hsplit : ∀ i : Fin n, (g.1 i).1 * θ =
                    (Kmax * θ) + (if i = i0 then Kmin * θ - Kmax * θ else 0) := by
                  intro i; dsimp [g]; split_ifs <;> ring
                simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq']
                simp only [Finset.mem_univ, ↓reduceIte]
                ring
              have hsum2 : (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, (g.2 p i).1 * θ) =
                  ((n * S.card : ℕ) : ℚ) * (Kmax * θ) := by
                simp only [g, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin,
                  nsmul_eq_mul]
                push_cast; ring
              rw [hsum1, hsum2]
              have hm_eq : (m : ℚ) = (n : ℚ) + ((n * S.card : ℕ) : ℚ) := by
                dsimp [m]; push_cast; ring
              have hcomb : Kmin * θ + ((n : ℚ) - 1) * (Kmax * θ) + ((n * S.card : ℕ) : ℚ) * (Kmax * θ) =
                  Kmin * θ + ((m : ℚ) - 1) * (Kmax * θ) := by rw [hm_eq]; ring
              linarith [hKmin_sum, hcomb]
            · intro i
              dsimp [g]
              split_ifs with h
              · subst h; simpa using hi0
              · simpa using hinf_ub i
            · intro p hp i
              have : Fact p.Prime := ⟨hS p hp⟩
              simpa [g] using hp_ub p hp i
          · let g : GridElem :=
              (fun _ => ⟨Kmax, hKmax_mem⟩,
               fun p i => if p = p0 ∧ i = i0 then ⟨Kmin, hKmin_mem⟩ else ⟨Kmax, hKmax_mem⟩)
            refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, ?_⟩
            · have hsum1 : ∑ i : Fin n, (g.1 i).1 * θ = (n : ℚ) * (Kmax * θ) := by
                simp [g, Finset.sum_const, nsmul_eq_mul]
              have hsum2 : (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, (g.2 p i).1 * θ) =
                  Kmin * θ + (((n * S.card : ℕ) : ℚ) - 1) * (Kmax * θ) := by
                have hsplit : ∀ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, (g.2 p i).1 * θ =
                    (n : ℚ) * (Kmax * θ) + (if p = p0 then Kmin * θ - Kmax * θ else 0) := by
                  intro p
                  by_cases hp : p = p0
                  · have hinner : ∀ i : Fin n, (g.2 p i).1 * θ =
                        Kmax * θ + (if i = i0 then Kmin * θ - Kmax * θ else 0) := by
                      intro i
                      dsimp only [g]
                      by_cases hi : i = i0
                      · rw [if_pos ⟨hp, hi⟩, if_pos hi]; ring
                      · rw [if_neg (fun h => hi h.2), if_neg hi]; ring
                    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq']
                    rw [if_pos (Finset.mem_univ i0), if_pos hp]
                  · have hinner : ∀ i : Fin n, (g.2 p i).1 * θ = Kmax * θ := by
                      intro i
                      dsimp only [g]
                      rw [if_neg (fun h => hp h.1)]
                    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    rw [if_neg hp, add_zero]
                simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_coe, nsmul_eq_mul, Finset.sum_ite_eq']
                simp only [Finset.mem_univ, if_true]
                push_cast; ring
              rw [hsum1, hsum2]
              have hm_eq : (m : ℚ) = (n : ℚ) + ((n * S.card : ℕ) : ℚ) := by
                dsimp [m]; push_cast; ring
              have hcomb : (n : ℚ) * (Kmax * θ) + (Kmin * θ + (((n * S.card : ℕ) : ℚ) - 1) * (Kmax * θ)) =
                  Kmin * θ + ((m : ℚ) - 1) * (Kmax * θ) := by rw [hm_eq]; ring
              linarith [hKmin_sum, hcomb]
            · intro i
              simpa [g] using hinf_ub i
            · intro p hp i
              have : Fact p.Prime := ⟨hS p hp⟩
              dsimp [g]
              split_ifs with h
              · rcases h with ⟨hp_eq, hi_eq⟩
                have hp0_eq : (⟨p, hp⟩ : {q : ℕ // q ∈ S}) = p0 := hp_eq
                subst hp0_eq hi_eq
                simpa using hp0
              · simpa using hp_ub p hp i
        obtain ⟨g, hg_mem, hginf, hgp⟩ := hex_g
        obtain ⟨V, hVg, hxV⟩ := (hT_of_spec g hg_mem).2 x hx0 hginf hgp
        exact ⟨V, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg_mem, hVg⟩), hxV⟩
      · -- Case A: every factor > M ^ (Kmin * θ)
        push Not at hsmall_factor
        have hinf_choose : ∀ i : Fin n, ∃ j : ↥I,
            |L_inf'.mulVec (fun k => (x k : ℝ)) i| ≤ (M : ℝ) ^ (((j.1 : ℝ) * (θ : ℝ))) ∧
            (M : ℝ) ^ ((((j.1 - 1 : ℤ) : ℝ) * (θ : ℝ))) < |L_inf'.mulVec (fun k => (x k : ℝ)) i| := by
          intro i
          obtain ⟨j, hjI, hj1, hj2⟩ := exists_least_grid_exp hKmin_le (hsmall_factor.1 i) (hinf_ub i)
          exact ⟨⟨j, hjI⟩, hj1, hj2⟩
        have hp_choose : ∀ p : {p : ℕ // p ∈ S}, ∀ i : Fin n,
            ∃ j : ↥I,
              (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
               ‖(L_p' p.1).mulVec (fun k => (x k : ℚ_[p.1])) i‖ ≤ (M : ℝ) ^ (((j.1 : ℝ) * (θ : ℝ))) ∧
               (M : ℝ) ^ ((((j.1 - 1 : ℤ) : ℝ) * (θ : ℝ))) < ‖(L_p' p.1).mulVec (fun k => (x k : ℚ_[p.1])) i‖) := by
          intro p i
          have : Fact p.1.Prime := ⟨hS p.1 p.2⟩
          obtain ⟨j, hjI, hj1, hj2⟩ := exists_least_grid_exp hKmin_le (hsmall_factor.2 p i) (hp_ub p.1 p.2 i)
          exact ⟨⟨j, hjI⟩, hj1, hj2⟩
        choose k_inf hk_inf_ub hk_inf_lb using hinf_choose
        choose k_p hk_p_ub hk_p_lb using hp_choose
        let g : GridElem := (k_inf, k_p)
        have hginf : ∀ i : Fin n,
            |L_inf'.mulVec (fun k => (x k : ℝ)) i| ≤ (M : ℝ) ^ (((g.1 i).1 * θ : ℚ) : ℝ) := by
          intro i; simpa [g] using hk_inf_ub i
        have hginf_lb : ∀ i : Fin n,
            (M : ℝ) ^ ((((g.1 i).1 - 1 : ℤ) * θ : ℚ) : ℝ) < |L_inf'.mulVec (fun k => (x k : ℝ)) i| := by
          intro i; simpa [g] using hk_inf_lb i
        have hgp : ∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ i : Fin n, ‖(L_p' p).mulVec (fun k => (x k : ℚ_[p])) i‖ ≤
              (M : ℝ) ^ (((g.2 ⟨p, hp⟩ i).1 * θ : ℚ) : ℝ) := by
          intro p hp i; simpa [g] using hk_p_ub ⟨p, hp⟩ i
        have hgp_lb : ∀ p : {p : ℕ // p ∈ S}, ∀ i : Fin n,
            haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
            (M : ℝ) ^ ((((g.2 p i).1 - 1 : ℤ) * θ : ℚ) : ℝ) < ‖(L_p' p.1).mulVec (fun k => (x k : ℚ_[p.1])) i‖ := by
          intro p i; simpa [g] using hk_p_lb p i
        -- Multiply lower bounds to show g ∈ Grid
        have hprod_lb :
            (M : ℝ) ^ ((∑ i : Fin n, (((k_inf i).1 - 1 : ℤ) * θ : ℚ) : ℝ) +
              (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, (((k_p p i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) <
            (∏ i : Fin n, |L_inf'.mulVec (fun j => (x j : ℝ)) i|) *
              (∏ p : {p : ℕ // p ∈ S},
                haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
                ∏ i : Fin n, ‖(L_p' p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) := by
          have hinf_prod_lb :
              (∏ i : Fin n, (M : ℝ) ^ ((((k_inf i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) <
                ∏ i : Fin n, |L_inf'.mulVec (fun j => (x j : ℝ)) i| :=
            Finset.prod_lt_prod (fun _ _ => by positivity)
              (fun i _ => (hginf_lb i).le) ⟨r0, Finset.mem_univ r0, hginf_lb r0⟩
          have hp_prod_lb :
              (∏ p : {p : ℕ // p ∈ S}, ∏ i : Fin n, (M : ℝ) ^ ((((k_p p i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) ≤
                ∏ p : {p : ℕ // p ∈ S},
                  haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
                  ∏ i : Fin n, ‖(L_p' p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖ := by
            refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun p _ => ?_
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
            have : Fact p.1.Prime := ⟨hS p.1 p.2⟩
            exact (hgp_lb p i).le
          have h1 : (∏ i : Fin n, (M : ℝ) ^ ((((k_inf i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) =
              (M : ℝ) ^ (∑ i : Fin n, ((((k_inf i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) := by
            rw [Real.rpow_sum_of_pos hM_pos]
          have h2 : (∏ p : {p : ℕ // p ∈ S}, ∏ i : Fin n, (M : ℝ) ^ ((((k_p p i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) =
              (M : ℝ) ^ (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, ((((k_p p i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) := by
            simp_rw [Real.rpow_sum_of_pos hM_pos]
          have h3 : (M : ℝ) ^ ((∑ i : Fin n, ((((k_inf i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) +
              (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, ((((k_p p i).1 - 1 : ℤ) * θ : ℚ) : ℝ))) =
              (M : ℝ) ^ (∑ i : Fin n, ((((k_inf i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) *
              (M : ℝ) ^ (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, ((((k_p p i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) :=
            Real.rpow_add hM_pos _ _
          rw [h3, ← h1, ← h2]
          have hpos2 : 0 < ∏ p : {p : ℕ // p ∈ S}, ∏ i : Fin n, (M : ℝ) ^ ((((k_p p i).1 - 1 : ℤ) * θ : ℚ) : ℝ) :=
            Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
          have hmul_a := mul_lt_mul_of_pos_right hinf_prod_lb hpos2
          have hnonneg : (0 : ℝ) ≤ ∏ i : Fin n, |L_inf'.mulVec (fun j => (x j : ℝ)) i| :=
            Finset.prod_nonneg fun _ _ => abs_nonneg _
          have hmul_b := mul_le_mul_of_nonneg_left hp_prod_lb hnonneg
          exact lt_of_lt_of_le hmul_a hmul_b
        have hexp_lt :
            ((∑ i : Fin n, ((k_inf i).1 - 1 : ℤ) * θ) +
              (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, ((k_p p i).1 - 1 : ℤ) * θ) : ℚ) < -δ0 := by
          have hr_lt : (M : ℝ) ^ ((((∑ i : Fin n, ((k_inf i).1 - 1 : ℤ) * θ) +
              (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, ((k_p p i).1 - 1 : ℤ) * θ) : ℚ) : ℝ)) <
              (M : ℝ) ^ (-(δ0 : ℝ)) := by
            have hcast_eq : (((∑ i : Fin n, ((k_inf i).1 - 1 : ℤ) * θ) +
                (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, ((k_p p i).1 - 1 : ℤ) * θ) : ℚ) : ℝ) =
                (∑ i : Fin n, ((((k_inf i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) +
                (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, ((((k_p p i).1 - 1 : ℤ) * θ : ℚ) : ℝ)) := by
              push_cast; rfl
            rw [hcast_eq]
            exact lt_trans hprod_lb hprod_norm
          exact_mod_cast (Real.rpow_lt_rpow_left_iff hM_gt1).mp hr_lt
        have hg_mem : g ∈ Grid := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hshift1 : (∑ i : Fin n, ((k_inf i).1 - 1 : ℤ) * θ) =
              (∑ i : Fin n, (k_inf i).1 * θ) - (n : ℚ) * θ := by
            have : ∀ i : Fin n, ((k_inf i).1 - 1 : ℤ) * θ = (k_inf i).1 * θ - θ := by
              intro i; push_cast; ring
            simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
          have hshift2 : (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, ((k_p p i).1 - 1 : ℤ) * θ) =
              (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, (k_p p i).1 * θ) - ((n * S.card : ℕ) : ℚ) * θ := by
            have : ∀ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, ((k_p p i).1 - 1 : ℤ) * θ =
                (∑ i : Fin n, (k_p p i).1 * θ) - (n : ℚ) * θ := by
              intro p
              have hsub : ∀ i : Fin n, ((k_p p i).1 - 1 : ℤ) * θ = (k_p p i).1 * θ - θ := by
                intro i; push_cast; ring
              simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_coe, nsmul_eq_mul]
            push_cast; ring
          rw [hshift1, hshift2] at hexp_lt
          have hm_theta : (n : ℚ) * θ + ((n * S.card : ℕ) : ℚ) * θ = δ0 / 2 := by
            have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
            have h1 : (n : ℚ) + ((n * S.card : ℕ) : ℚ) = (m : ℚ) := by dsimp [m]; push_cast; ring
            calc (n : ℚ) * θ + ((n * S.card : ℕ) : ℚ) * θ
                = (m : ℚ) * (δ0 / (2 * (m : ℚ))) := by rw [← add_mul, h1]
              _ = δ0 / 2 := by field_simp
          change (∑ i : Fin n, (k_inf i).1 * θ) + (∑ p : {p : ℕ // p ∈ S}, ∑ i : Fin n, (k_p p i).1 * θ) ≤ -(δ0 / 2)
          linarith
        obtain ⟨V, hVg, hxV⟩ := (hT_of_spec g hg_mem).2 x hx0 hginf hgp
        exact ⟨V, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg_mem, hVg⟩), hxV⟩
