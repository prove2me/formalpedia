-- Prove2me | solution 1 for DimFreeShadow.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:54:31.10227+00:00
-- url     : https://prove2.me/submissions/3cbb2781-0885-47d7-a0b9-d1cf1089145e

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_76.hex_65.Def_DimFreeShadow_IsShadowStrategy
import Definitions.hex_dc.hex_6f.Def_DimFreeShadow_gridValue
import Definitions.hex_b9.hex_63.Def_DimFreeShadow_traceDistance
import Definitions.hex_f0.hex_d4.Def_PrettyGoodShadow_obs
import Theorems.hex_42.hex_db.Thm_CliffordCert_Optimal_Tools_hermitian_norm_facts
import Theorems.hex_e6.hex_9e.Thm_PosSemidefEntry_norm_sq_le_diag_mul_diag
import Theorems.hex_27.hex_22.Thm_DimFreeShadow_lemma_5_1
import Theorems.hex_5a.hex_2c.Thm_DimFreeShadow_Supplement_theorem_5_4
import Theorems.hex_48.hex_9d.Thm_PrettyGoodShadow_theorem_4_2

set_option autoImplicit false
set_option linter.unusedSectionVars false

open DimFreeShadow Matrix
open ShadowTomography.UpperBound (tensorPow)
open scoped MatrixOrder ComplexOrder

namespace W46

section effect

open scoped Matrix.Norms.L2Operator in
theorem effect_norm_le_one {n : Type} [Fintype n] [DecidableEq n] (E : Matrix n n ℂ)
    (hE : QAlgorithms.IsEffect E) : ‖E‖ ≤ 1 := by
  have h0 : 0 ≤ E := Matrix.nonneg_iff_posSemidef.mpr hE.1
  have h1 : E ≤ 1 := Matrix.le_iff.mpr hE.2
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg E h0).2 h1

end effect

/-! ### Tensor powers -/

section tensor

variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

def tprod (A : Fin T → Matrix d d ℂ) : Matrix (Fin T → d) (Fin T → d) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tprod_mul (A B : Fin T → Matrix d d ℂ) :
    tprod A * tprod B = tprod (fun i => A i * B i) := by
  ext x z
  simp only [tprod, mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : d) => A i (x i) b * B i b (z i))]

theorem tprod_conjTranspose (A : Fin T → Matrix d d ℂ) :
    (tprod A)ᴴ = tprod (fun i => (A i)ᴴ) := by
  ext x y
  simp [tprod, conjTranspose_apply, star_prod]

theorem tprod_posSemidef (A : Fin T → Matrix d d ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tprod A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix d d ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tprod A = (tprod B)ᴴ * tprod B := by
    rw [tprod_conjTranspose, tprod_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_tprod (A : Fin T → Matrix d d ℂ) : (tprod A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, tprod]
  exact (Fintype.prod_sum (fun i (a : d) => A i a a)).symm

theorem tensorPow_eq_tprod (ρ : Matrix d d ℂ) : tensorPow ρ T = tprod (fun _ => ρ) := rfl

theorem trace_mul_posSemidef_nonneg {m : Type} [Fintype m] [DecidableEq m]
    (M P : Matrix m m ℂ) (hM : M.PosSemidef) (hP : P.PosSemidef) : 0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem prob_nonneg (ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (N : Matrix (Fin T → d) (Fin T → d) ℂ) (hN : N.PosSemidef) :
    0 ≤ (N * tensorPow ρ T).trace.re := by
  have h := trace_mul_posSemidef_nonneg N (tensorPow ρ T) hN (tprod_posSemidef _ (fun _ => hρ.1))
  exact (Complex.nonneg_iff.mp h).1

theorem trace_tensorPow (ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (tensorPow ρ T).trace = 1 := by
  rw [tensorPow_eq_tprod, trace_tprod]
  simp [hρ.2]

/-- The outcome probabilities of a POVM sum to one. -/
theorem sum_prob_eq_one {Z : Type} [Fintype Z] (ρ : Matrix d d ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (N : Z → Matrix (Fin T → d) (Fin T → d) ℂ)
    (hN : QAlgorithms.IsPOVM N) : ∑ z, (N z * tensorPow ρ T).trace.re = 1 := by
  have h1 : ∑ z, (N z * tensorPow ρ T).trace = ((∑ z, N z) * tensorPow ρ T).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
  rw [← Complex.re_sum, h1, hN.2, Matrix.one_mul, trace_tensorPow ρ hρ]
  simp

end tensor

/-! ### Rounding to the grid -/

section grid

theorem gridSize_pos (ϵ : ℝ) (hϵ : 0 < ϵ) : (0 : ℝ) < (gridSize ϵ : ℝ) := by
  unfold gridSize
  exact_mod_cast Nat.ceil_pos.mpr (by positivity)

theorem inv_gridSize_le (ϵ : ℝ) (hϵ : 0 < ϵ) : 1 / (gridSize ϵ : ℝ) ≤ ϵ / 2 := by
  have hK := gridSize_pos ϵ hϵ
  have h2 : 2 / ϵ ≤ (gridSize ϵ : ℝ) := by unfold gridSize; exact Nat.le_ceil _
  rw [div_le_iff₀ hK]
  have : 2 ≤ ϵ * (gridSize ϵ : ℝ) := by
    rw [div_le_iff₀ hϵ] at h2; linarith
  linarith

/-- Rounding a real number down to the grid `{k / K}` and clamping into `[0, 1]`. -/
noncomputable def rnd (ϵ : ℝ) (u : ℝ) : Fin (gridSize ϵ + 1) :=
  ⟨min (gridSize ϵ) ⌊u * (gridSize ϵ : ℝ)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem rnd_spec (ϵ : ℝ) (hϵ : 0 < ϵ) (u t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |((rnd ϵ u : ℕ) : ℝ) / (gridSize ϵ : ℝ) - t| ≤ |u - t| + 1 / (gridSize ϵ : ℝ) := by
  have hK := gridSize_pos ϵ hϵ
  set K := gridSize ϵ with hKdef
  have hval : ((rnd ϵ u : ℕ) : ℝ) = ((min K ⌊u * (K : ℝ)⌋₊ : ℕ) : ℝ) := rfl
  rw [hval]
  have hinv : 0 < 1 / (K : ℝ) := by positivity
  rcases le_or_gt u 0 with hu | hu
  · have hfl : ⌊u * (K : ℝ)⌋₊ = 0 := Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hu hK.le)
    rw [hfl]
    simp only [Nat.zero_le, min_eq_right, Nat.cast_zero, zero_div, zero_sub, abs_neg]
    rw [abs_of_nonneg ht0, abs_of_nonpos (by linarith)]
    linarith
  rcases le_or_gt 1 u with hu1 | hu1
  · have hfl : K ≤ ⌊u * (K : ℝ)⌋₊ := by
      apply Nat.le_floor
      nlinarith
    rw [min_eq_left hfl, div_self hK.ne']
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have hle : (⌊u * (K : ℝ)⌋₊ : ℝ) ≤ u * K := Nat.floor_le (by positivity)
    have hlt : u * K < (⌊u * (K : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl : ⌊u * (K : ℝ)⌋₊ ≤ K := by
      have : (⌊u * (K : ℝ)⌋₊ : ℝ) ≤ K := by nlinarith
      exact_mod_cast this
    rw [min_eq_right hfl]
    have h1 : (⌊u * (K : ℝ)⌋₊ : ℝ) / K ≤ u := by rw [div_le_iff₀ hK]; linarith
    have h2 : u - 1 / K < (⌊u * (K : ℝ)⌋₊ : ℝ) / K := by
      have e : u - 1 / (K : ℝ) = (u * K - 1) / K := by field_simp
      rw [e, div_lt_div_iff_of_pos_right hK]; linarith
    have := abs_sub_le ((⌊u * (K : ℝ)⌋₊ : ℝ) / K) u t
    have h3 : |(⌊u * (K : ℝ)⌋₊ : ℝ) / K - u| ≤ 1 / K := by
      rw [abs_le]; constructor <;> linarith
    linarith

/-- Rounding a vector to a grid point. -/
noncomputable def rndGrid {M : ℕ} (ϵ : ℝ) (v : Fin M → ℝ) : Grid M ϵ := fun j => rnd ϵ (v j)

theorem rndGrid_spec {M : ℕ} (ϵ : ℝ) (hϵ : 0 < ϵ) (v : Fin M → ℝ) (j : Fin M) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : |v j - t| ≤ ϵ / 2) :
    |gridValue (rndGrid ϵ v) j - t| ≤ ϵ := by
  have := rnd_spec ϵ hϵ (v j) t ht0 ht1
  have h2 := inv_gridSize_le ϵ hϵ
  unfold gridValue rndGrid
  linarith

theorem gridValue_mem {M : ℕ} {ϵ : ℝ} (hϵ : 0 < ϵ) (z : Grid M ϵ) (j : Fin M) :
    0 ≤ gridValue z j ∧ gridValue z j ≤ 1 := by
  have hK := gridSize_pos ϵ hϵ
  unfold gridValue
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hK]
  have := (z j).isLt
  exact_mod_cast Nat.lt_succ_iff.mp this

end grid

end W46

/-! ### Push-forward of a POVM along a map of outcomes -/

namespace W46

section push

variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

noncomputable def push {Z W : Type} [Fintype Z] [DecidableEq W] {m : Type}
    (N : Z → Matrix m m ℂ) (r : Z → W) : W → Matrix m m ℂ :=
  fun w => ∑ z ∈ Finset.univ.filter (fun z => r z = w), N z

theorem push_povm {Z W : Type} [Fintype Z] [Fintype W] [DecidableEq W] {m : Type} [Fintype m]
    [DecidableEq m] (N : Z → Matrix m m ℂ) (r : Z → W) (hN : QAlgorithms.IsPOVM N) :
    QAlgorithms.IsPOVM (push N r) := by
  refine ⟨fun w => ?_, ?_⟩
  · exact posSemidef_sum _ (fun z _ => hN.1 z)
  · unfold push
    rw [Finset.sum_fiberwise Finset.univ r N]
    exact hN.2

theorem effect_trace_mem (E σ : Matrix d d ℂ) (hE : QAlgorithms.IsEffect E)
    (hσ : WildeQIT.IsDensityOperator σ) : 0 ≤ (E * σ).trace.re ∧ (E * σ).trace.re ≤ 1 := by
  have h1 := trace_mul_posSemidef_nonneg E σ hE.1 hσ.1
  have h2 := trace_mul_posSemidef_nonneg (1 - E) σ hE.2 hσ.1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.2] at h2
  have h1' := (Complex.nonneg_iff.mp h1).1
  have h2' := (Complex.nonneg_iff.mp h2).1
  simp only [Complex.sub_re, Complex.one_re] at h2'
  exact ⟨h1', by linarith⟩

theorem push_failure {Z : Type} [Fintype Z] {M : ℕ} (E : Fin M → Matrix d d ℂ)
    (hE : ∀ j, QAlgorithms.IsEffect (E j)) (ϵ : ℝ) (hϵ : 0 < ϵ)
    (N : Z → Matrix (Fin T → d) (Fin T → d) ℂ) (hN : QAlgorithms.IsPOVM N) (g : Z → Fin M → ℝ)
    (σ : Matrix d d ℂ) (hσ : WildeQIT.IsDensityOperator σ)
    {_ : DecidablePred fun z => ∀ i, |g z i - PrettyGoodShadow.obs (E i) σ| ≤ ϵ / 2} :
    failureProb E (push N (fun z => rndGrid ϵ (g z))) gridValue ϵ σ ≤
      1 - ∑ z ∈ Finset.univ.filter (fun z => ∀ i, |g z i - PrettyGoodShadow.obs (E i) σ| ≤ ϵ / 2),
        (N z * tensorPow σ T).trace.re := by
  classical
  set f : Z → ℝ := fun z => (N z * tensorPow σ T).trace.re with hf
  have hf0 : ∀ z, 0 ≤ f z := fun z => prob_nonneg σ hσ (N z) (hN.1 z)
  have hf1 : ∑ z, f z = 1 := sum_prob_eq_one σ hσ N hN
  unfold failureProb
  set Wf := Finset.univ.filter
    (fun w : Grid M ϵ => ∃ j, ϵ < |gridValue w j - (Matrix.trace (E j * σ)).re|) with hWf
  set r : Z → Grid M ϵ := fun z => rndGrid ϵ (g z) with hr
  have hexp : ∀ w, (push N r w * tensorPow σ T).trace.re =
      ∑ z ∈ Finset.univ.filter (fun z => r z = w), f z := by
    intro w
    unfold push
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hsum : ∑ w ∈ Wf, (push N r w * tensorPow σ T).trace.re =
      ∑ z ∈ Finset.univ.filter (fun z => r z ∈ Wf), f z := by
    simp_rw [hexp, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_ite_eq]
  rw [hsum]
  set S := Finset.univ.filter
    (fun z => ∀ i, |g z i - PrettyGoodShadow.obs (E i) σ| ≤ ϵ / 2) with hS
  have hsub : Finset.univ.filter (fun z => r z ∈ Wf) ⊆ Finset.univ.filter (fun z => z ∉ S) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro hzS
    rw [hS, Finset.mem_filter] at hzS
    rw [hWf, Finset.mem_filter] at hz
    obtain ⟨j, hj⟩ := hz.2
    have ht := effect_trace_mem (E j) σ (hE j) hσ
    have := rndGrid_spec ϵ hϵ (g z) j _ ht.1 ht.2 (hzS.2 j)
    linarith
  have h1 : ∑ z ∈ Finset.univ.filter (fun z => r z ∈ Wf), f z ≤
      ∑ z ∈ Finset.univ.filter (fun z => z ∉ S), f z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hf0 z)
  have h2 : ∑ z ∈ Finset.univ.filter (fun z => z ∈ S), f z +
      ∑ z ∈ Finset.univ.filter (fun z => z ∉ S), f z = ∑ z, f z :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have h3 : ∑ z ∈ Finset.univ.filter (fun z => z ∈ S), f z = ∑ z ∈ S, f z := by
    congr 1
    ext z
    simp
  linarith

end push

/-! ### The convex compact set of grid POVMs -/

section povmset

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The real vector space carrying grid POVMs on `T` copies. -/
abbrev Vsp (M : ℕ) (ϵ : ℝ) (T : ℕ) (d : Type) : Type :=
  Grid M ϵ → (Fin T → d) → (Fin T → d) → ℂ

def toPOVM {M : ℕ} {ϵ : ℝ} {T : ℕ} (N : Vsp M ϵ T d) :
    Grid M ϵ → Matrix (Fin T → d) (Fin T → d) ℂ := fun w => Matrix.of (N w)

def Lset (M : ℕ) (ϵ : ℝ) (T : ℕ) (d : Type) [Fintype d] [DecidableEq d] : Set (Vsp M ϵ T d) :=
  {N | QAlgorithms.IsPOVM (toPOVM N)}

theorem Lset_nonempty (M : ℕ) (ϵ : ℝ) (T : ℕ) : (Lset M ϵ T d).Nonempty := by
  classical
  let w₀ : Grid M ϵ := fun _ => 0
  refine ⟨fun w => if w = w₀ then (1 : Matrix (Fin T → d) (Fin T → d) ℂ) else 0, ?_, ?_⟩
  · intro w
    unfold toPOVM
    by_cases hw : w = w₀
    · simp only [hw]; exact PosSemidef.one
    · simp only [hw]; exact PosSemidef.zero
  · show ∑ x, (if x = w₀ then (1 : Matrix (Fin T → d) (Fin T → d) ℂ) else 0) = 1
    rw [Finset.sum_ite_eq']
    simp

theorem Lset_convex (M : ℕ) (ϵ : ℝ) (T : ℕ) : Convex ℝ (Lset M ϵ T d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun w => ?_, ?_⟩
  · have e : toPOVM (a • x + b • y) w = (a : ℂ) • toPOVM x w + (b : ℂ) • toPOVM y w := by
      ext i j
      simp [toPOVM, Complex.real_smul]
    rw [e]
    exact ((hx.1 w).smul (by exact_mod_cast ha)).add ((hy.1 w).smul (by exact_mod_cast hb))
  · have e : ∀ w, toPOVM (a • x + b • y) w = (a : ℂ) • toPOVM x w + (b : ℂ) • toPOVM y w := by
      intro w
      ext i j
      simp [toPOVM, Complex.real_smul]
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hx.2, hy.2, ← add_smul]
    have : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [this, one_smul]

theorem posSemidef_isClosed {m : Type} [Fintype m] [DecidableEq m] :
    IsClosed {A : Matrix m m ℂ | A.PosSemidef} := by
  have e : {A : Matrix m m ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ x : m → ℂ, {A | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [posSemidef_iff_dotProduct_mulVec]
    rfl
  rw [e]
  refine IsClosed.inter (isClosed_eq continuous_id.matrix_conjTranspose continuous_id) ?_
  refine isClosed_iInter (fun x => ?_)
  exact isClosed_le continuous_const
    (Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const))

theorem povm_entry_le {M : ℕ} {ϵ : ℝ} {T : ℕ} (N : Vsp M ϵ T d) (hN : N ∈ Lset M ϵ T d)
    (w : Grid M ϵ) (x y : Fin T → d) : ‖N w x y‖ ≤ 1 := by
  have hdiag : ∀ x, (N w x x).re ≤ 1 := by
    intro x
    have hs : ∑ w', (toPOVM N w') x x = 1 := by
      have h := congrArg (fun A : Matrix (Fin T → d) (Fin T → d) ℂ => A x x) hN.2
      simp only [Matrix.sum_apply, Matrix.one_apply_eq] at h
      exact h
    have hs' : ∑ w', ((toPOVM N w') x x).re = 1 := by
      rw [← Complex.re_sum, hs, Complex.one_re]
    have hnn : ∀ w', 0 ≤ ((toPOVM N w') x x).re := fun w' =>
      (Complex.nonneg_iff.mp ((hN.1 w').diag_nonneg)).1
    have := Finset.single_le_sum (fun w' _ => hnn w') (Finset.mem_univ w)
    rw [hs'] at this
    exact this
  have hcs := PosSemidefEntry.norm_sq_le_diag_mul_diag (hN.1 w) x y
  have hx0 : 0 ≤ (N w x x).re := (Complex.nonneg_iff.mp ((hN.1 w).diag_nonneg (i := x))).1
  have hy0 : 0 ≤ (N w y y).re := (Complex.nonneg_iff.mp ((hN.1 w).diag_nonneg (i := y))).1
  have hprod : (N w x x).re * (N w y y).re ≤ 1 := by
    have := mul_le_mul (hdiag x) (hdiag y) hy0 zero_le_one
    linarith
  have hsq : ‖N w x y‖ ^ 2 ≤ 1 := le_trans hcs hprod
  nlinarith [norm_nonneg (N w x y)]

theorem Lset_isCompact (M : ℕ) (ϵ : ℝ) (T : ℕ) : IsCompact (Lset M ϵ T d) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have e : Lset M ϵ T d = (⋂ w, {N : Vsp M ϵ T d | (toPOVM N w).PosSemidef}) ∩
        {N | ∑ w, toPOVM N w = 1} := by
      ext N
      simp only [Lset, QAlgorithms.IsPOVM, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    have hc : ∀ w, Continuous (fun N : Vsp M ϵ T d => toPOVM N w) := fun w =>
      continuous_matrix (fun i j => (continuous_apply j).comp
        ((continuous_apply i).comp (continuous_apply w)))
    refine IsClosed.inter (isClosed_iInter (fun w => ?_)) ?_
    · exact posSemidef_isClosed.preimage (hc w)
    · exact isClosed_eq (continuous_finsetSum _ (fun w _ => hc w)) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun N hN => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun w => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun x => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun y => ?_)
    exact povm_entry_le N hN w x y

/-- A linear functional of a grid POVM. -/
theorem lin_cont {M : ℕ} {ϵ : ℝ} {T : ℕ} (S : Finset (Grid M ϵ))
    (P : Matrix (Fin T → d) (Fin T → d) ℂ) :
    Continuous (fun N : Vsp M ϵ T d => ∑ w ∈ S, (toPOVM N w * P).trace.re) := by
  refine continuous_finsetSum _ (fun w _ => ?_)
  simp only [toPOVM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Complex.re_sum]
  fun_prop

theorem lin_affine {M : ℕ} {ϵ : ℝ} {T : ℕ} (S : Finset (Grid M ϵ))
    (P : Matrix (Fin T → d) (Fin T → d) ℂ) (x y : Vsp M ϵ T d) (a b : ℝ) :
    ∑ w ∈ S, (toPOVM (a • x + b • y) w * P).trace.re =
      a * ∑ w ∈ S, (toPOVM x w * P).trace.re + b * ∑ w ∈ S, (toPOVM y w * P).trace.re := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have e : toPOVM (a • x + b • y) w = (a : ℂ) • toPOVM x w + (b : ℂ) • toPOVM y w := by
    ext i j
    simp [toPOVM, Complex.real_smul]
  rw [e, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

end povmset

/-! ### Finite trace-distance nets of states -/

section net

theorem density_entry_le {n : Type} [Fintype n] (ρ : Matrix n n ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (i j : n) : ‖ρ i j‖ ≤ 1 := by
  have hdiag : ∀ x, (ρ x x).re ≤ 1 := by
    intro x
    have hs' : ∑ x', (ρ x' x').re = 1 := by
      have := hρ.2
      rw [Matrix.trace] at this
      rw [← Complex.re_sum]
      simp only [Matrix.diag] at this
      rw [this, Complex.one_re]
    have hnn : ∀ x', 0 ≤ (ρ x' x').re := fun x' =>
      (Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := x'))).1
    have := Finset.single_le_sum (fun x' _ => hnn x') (Finset.mem_univ x)
    rw [hs'] at this
    exact this
  have hcs := PosSemidefEntry.norm_sq_le_diag_mul_diag hρ.1 i j
  have hx0 : 0 ≤ (ρ i i).re := (Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := i))).1
  have hy0 : 0 ≤ (ρ j j).re := (Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := j))).1
  have hprod : (ρ i i).re * (ρ j j).re ≤ 1 := by
    have := mul_le_mul (hdiag i) (hdiag j) hy0 zero_le_one
    linarith
  have hsq : ‖ρ i j‖ ^ 2 ≤ 1 := le_trans hcs hprod
  nlinarith [norm_nonneg (ρ i j)]

theorem hsSq_le {n : Type} [Fintype n] (X : Matrix n n ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hX : ∀ i j, ‖X i j‖ ≤ r) : CliffordCert.Optimal.hsSq X ≤ (Fintype.card n : ℝ) ^ 2 * r ^ 2 := by
  have e : CliffordCert.Optimal.hsSq X = ∑ i, ∑ j, ‖X j i‖ ^ 2 := by
    unfold CliffordCert.Optimal.hsSq
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [e]
  have hb : ∀ i j, ‖X j i‖ ^ 2 ≤ r ^ 2 := fun i j =>
    pow_le_pow_left₀ (norm_nonneg _) (hX j i) 2
  calc ∑ i, ∑ j, ‖X j i‖ ^ 2 ≤ ∑ _i : n, ∑ _j : n, r ^ 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j))
    _ = (Fintype.card n : ℝ) ^ 2 * r ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]; ring

theorem exists_net {n : Type} [Fintype n] [DecidableEq n] (s : ℝ) (hs : 0 < s) :
    ∃ Fs : Finset (Matrix n n ℂ), (∀ σ ∈ Fs, WildeQIT.IsDensityOperator σ) ∧
      ∀ ρ : Matrix n n ℂ, WildeQIT.IsDensityOperator ρ → ∃ σ ∈ Fs, traceDistance ρ σ ≤ s := by
  classical
  set c : ℝ := (Fintype.card n : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set S : Set (n → n → ℂ) := {A | WildeQIT.IsDensityOperator (Matrix.of A)} with hS
  have hSb : S ⊆ Metric.closedBall 0 1 := by
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j => ?_)
    exact density_entry_le (Matrix.of A) hA i j
  have hTB : TotallyBounded S :=
    (isCompact_closedBall (0 : n → n → ℂ) 1).totallyBounded.subset hSb
  set r : ℝ := s / (c ^ 2 + 1) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨t, htS, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded hTB r hr0
  refine ⟨htf.toFinset.image Matrix.of, ?_, ?_⟩
  · intro σ hσ
    rw [Finset.mem_image] at hσ
    obtain ⟨A, hA, rfl⟩ := hσ
    rw [Set.Finite.mem_toFinset] at hA
    exact htS hA
  · intro ρ hρ
    have hρS : (Matrix.of.symm ρ) ∈ S := hρ
    have := hcov hρS
    rw [Set.mem_iUnion₂] at this
    obtain ⟨y, hyt, hy⟩ := this
    refine ⟨Matrix.of y, Finset.mem_image.mpr ⟨y, (Set.Finite.mem_toFinset htf).mpr hyt, rfl⟩, ?_⟩
    have hyS : WildeQIT.IsDensityOperator (Matrix.of y) := htS hyt
    rw [Metric.mem_ball] at hy
    have hent : ∀ i j, ‖(ρ - Matrix.of y) i j‖ ≤ r := by
      intro i j
      have h1 : dist (Matrix.of.symm ρ i j) (y i j) ≤ dist (Matrix.of.symm ρ) y :=
        (dist_le_pi_dist (Matrix.of.symm ρ i) (y i) j).trans (dist_le_pi_dist _ _ i)
      rw [Matrix.sub_apply, ← dist_eq_norm]
      exact le_trans h1 hy.le
    have hherm : (ρ - Matrix.of y).IsHermitian := hρ.1.isHermitian.sub hyS.1.isHermitian
    have hfacts := (CliffordCert.Optimal.Tools.hermitian_norm_facts (ρ - Matrix.of y) hherm).2.2.1
    have hhs := hsSq_le (ρ - Matrix.of y) r hr0.le hent
    have hhsn : CliffordCert.Optimal.hsNorm (ρ - Matrix.of y) ≤ c * r := by
      unfold CliffordCert.Optimal.hsNorm
      rw [Real.sqrt_le_left (by positivity)]
      calc CliffordCert.Optimal.hsSq (ρ - Matrix.of y) ≤ c ^ 2 * r ^ 2 := hhs
        _ = (c * r) ^ 2 := by ring
    have hsqrt : Real.sqrt c ≤ c + 1 := by
      have := Real.sqrt_le_sqrt (show c ≤ (c + 1) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    unfold traceDistance
    have hstep : WildeQIT.traceNorm (ρ - Matrix.of y) ≤ (c + 1) * (c * r) := by
      calc WildeQIT.traceNorm (ρ - Matrix.of y)
          ≤ Real.sqrt c * CliffordCert.Optimal.hsNorm (ρ - Matrix.of y) := hfacts
        _ ≤ (c + 1) * (c * r) := by
          have hn0 : 0 ≤ CliffordCert.Optimal.hsNorm (ρ - Matrix.of y) := by
            unfold CliffordCert.Optimal.hsNorm; exact Real.sqrt_nonneg _
          exact mul_le_mul hsqrt hhsn hn0 (by linarith)
    have hfin : (c + 1) * (c * r) ≤ 2 * s := by
      have e : (c + 1) * (c * r) = (c ^ 2 + c) * r := by ring
      rw [e, hr]
      rw [mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      have h1 : c ^ 2 + c ≤ 2 * (c ^ 2 + 1) := by nlinarith [sq_nonneg (c - 1 / 2)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hs.le]
    linarith

end net

end W46

namespace W46

/-! ### A strategy using no copies -/

section zero

theorem zero_copy_strategy {d : Type} [Fintype d] [DecidableEq d] (E : Fin 1 → Matrix d d ℂ)
    (hE : ∀ j, QAlgorithms.IsEffect (E j)) (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 1 - ε / 3 ≤ δ) :
    ∃ (Z : Type) (_ : Fintype Z) (Nz : Z → Matrix (Fin 0 → d) (Fin 0 → d) ℂ)
      (g : Z → Fin 1 → ℝ), IsShadowStrategy E Nz g ε δ := by
  set ϵ₀ : ℝ := 2 * ε with hϵ₀
  have hϵ₀pos : 0 < ϵ₀ := by positivity
  set K : ℕ := gridSize ϵ₀ with hKdef
  have hKpos : (0 : ℝ) < K := gridSize_pos ϵ₀ hϵ₀pos
  have hcard : (Fintype.card (Grid 1 ϵ₀) : ℝ) = K + 1 := by
    simp [Grid, hKdef]
  set c : ℝ := 1 / ((K : ℝ) + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨Grid 1 ϵ₀, inferInstance, fun _ => (c : ℂ) • 1, gridValue, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro z
    exact PosSemidef.one.smul (by exact_mod_cast hc0)
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have : ((Fintype.card (Grid 1 ϵ₀) : ℕ) : ℂ) * (c : ℂ) = 1 := by
      have h2 : ((Fintype.card (Grid 1 ϵ₀) : ℕ) : ℝ) * c = 1 := by
        rw [hcard, hc]; field_simp
      exact_mod_cast h2
    rw [this, one_smul]
  · intro z j
    exact gridValue_mem hϵ₀pos z j
  · intro ρ hρ
    unfold failureProb
    refine le_trans (Finset.sum_le_card_nsmul _ _ c (fun z _ => le_of_eq ?_)) ?_
    · beta_reduce
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_tensorPow ρ hρ]
      simp
    rw [nsmul_eq_mul]
    set t : Fin 1 → ℝ := fun j => (E j * ρ).trace.re with ht
    set z₀ : Grid 1 ϵ₀ := rndGrid ϵ₀ t with hz₀
    have hz₀ok : ∀ j, |gridValue z₀ j - (E j * ρ).trace.re| ≤ ε := by
      intro j
      have hm := effect_trace_mem (E j) ρ (hE j) hρ
      have h1 := rnd_spec ϵ₀ hϵ₀pos (t j) (t j) hm.1 hm.2
      have h2 := inv_gridSize_le ϵ₀ hϵ₀pos
      simp only [sub_self, abs_zero, zero_add] at h1
      have e : gridValue z₀ j = ((rnd ϵ₀ (t j) : ℕ) : ℝ) / (gridSize ϵ₀ : ℝ) := rfl
      rw [e]
      have e2 : ϵ₀ / 2 = ε := by rw [hϵ₀]; ring
      have e3 : t j = (E j * ρ).trace.re := rfl
      rw [← e3]
      linarith
    have hK1 : (K : ℝ) + 1 ≤ 3 / ε := by
      have h1 : (K : ℝ) < 2 / ϵ₀ + 1 := by
        rw [hKdef]; unfold gridSize; exact Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 / ϵ₀ = 1 / ε := by rw [hϵ₀]; field_simp
      have h3 : 1 / ε + 2 ≤ 3 / ε := by
        rw [div_add' _ _ _ hε.ne', div_le_div_iff_of_pos_right hε]; linarith
      linarith
    have hfinal : ∀ (p : Grid 1 ϵ₀ → Prop) {_ : DecidablePred p},
        (∀ z, p z → ∃ j, ε < |gridValue z j - (E j * ρ).trace.re|) →
        ((Finset.univ.filter p).card : ℝ) * c ≤ δ := by
      intro p _ hp
      have hnp : ¬ p z₀ := fun h => by
        obtain ⟨j, hj⟩ := hp z₀ h
        have := hz₀ok j
        linarith
      have hsub : Finset.univ.filter p ⊆ Finset.univ.erase z₀ := by
        intro z hz
        rw [Finset.mem_filter] at hz
        rw [Finset.mem_erase]
        exact ⟨fun h => hnp (h ▸ hz.2), Finset.mem_univ _⟩
      have hcardle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcardle
      have h1 : Fintype.card (Grid 1 ϵ₀) = K + 1 := by exact_mod_cast hcard
      rw [h1] at hcardle
      have hcardle' : ((Finset.univ.filter p).card : ℝ) ≤ K := by
        exact_mod_cast (by omega : _ ≤ K)
      calc ((Finset.univ.filter p).card : ℝ) * c ≤ (K : ℝ) * c :=
            mul_le_mul_of_nonneg_right hcardle' hc0
        _ = 1 - 1 / ((K : ℝ) + 1) := by rw [hc]; field_simp; ring
        _ ≤ 1 - ε / 3 := by
          have : ε / 3 ≤ 1 / ((K : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have := mul_le_mul_of_nonneg_left hK1 hε.le
            rw [mul_div_cancel₀ _ hε.ne'] at this
            linarith
          linarith
        _ ≤ δ := hδ
    exact hfinal _ (fun z hz => hz)

end zero

/-! ### The main route: minimax on a net, then extension to all states -/

section main

theorem main_route {d : Type} [Fintype d] [DecidableEq d] {M : ℕ} (E : Fin M → Matrix d d ℂ)
    (hE : ∀ j, QAlgorithms.IsEffect (E j)) (ε δ β : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ : 0 < β)
    (hβδ : β < δ) (hδ1 : δ < 1) (T : ℕ) (hT : 1 ≤ T)
    (hC : ∀ {L : Type} [Fintype L] (ρ : L → Matrix d d ℂ),
      (∀ x, WildeQIT.IsDensityOperator (ρ x)) →
      ∀ p : L → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      ∃ (Z : Type) (_ : Fintype Z) (N : Z → Matrix (Fin T → d) (Fin T → d) ℂ)
        (g : Z → Fin M → ℝ), QAlgorithms.IsPOVM N ∧
        1 - β ≤ ∑ x, p x * ∑ z with (∀ i, |g z i - PrettyGoodShadow.obs (E i) (ρ x)| ≤ ε / 4),
          (N z * tensorPow (ρ x) T).trace.re) :
    ∃ N : Grid M (ε / 2) → Matrix (Fin T → d) (Fin T → d) ℂ,
      IsShadowStrategy E N gridValue ε δ := by
  classical
  set ϵ : ℝ := ε / 2 with hϵdef
  have hϵ : 0 < ϵ := by positivity
  have hϵε : ϵ < ε := by linarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set s : ℝ := min (ε - ϵ) ((δ - β) / T) with hsdef
  have hs0 : 0 < s := lt_min (by linarith) (div_pos (by linarith) hTpos)
  obtain ⟨Fs, hFs, hnet⟩ := exists_net (n := d) s hs0
  -- a grid POVM that is good on the whole net
  have hgood : ∃ N ∈ Lset M ϵ T d, ∀ σ ∈ Fs, failureProb E (toPOVM N) gridValue ϵ σ ≤ β := by
    by_cases hne : Fs.Nonempty
    · let I := {σ // σ ∈ Fs}
      haveI : Nonempty I := ⟨⟨hne.choose, hne.choose_spec⟩⟩
      let f : I → Vsp M ϵ T d → ℝ := fun i N => failureProb E (toPOVM N) gridValue ϵ i.1
      have hfc : ∀ i, ContinuousOn (f i) (Lset M ϵ T d) := by
        intro i
        simp only [f]
        unfold failureProb
        exact (lin_cont _ _).continuousOn
      have hfa : ∀ i, ∀ x ∈ Lset M ϵ T d, ∀ y ∈ Lset M ϵ T d, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          a + b = 1 → f i (a • x + b • y) = a * f i x + b * f i y := by
        intro i x _ y _ a b _ _ _
        simp only [f]
        unfold failureProb
        exact lin_affine _ _ x y a b
      have hmm := (DimFreeShadow.lemma_5_1 (Lset M ϵ T d) (Lset_nonempty M ϵ T)
        (Lset_isCompact M ϵ T) (Lset_convex M ϵ T) f hfc hfa).2 β
      obtain ⟨N, hNL, hNf⟩ := hmm (by
        intro π hπ
        obtain ⟨Z, hZ, Nz, g, hPOVM, hsucc⟩ :=
          hC (fun i : I => i.1) (fun i => hFs i.1 i.2) π hπ.1 hπ.2
        let N' : Grid M ϵ → Matrix (Fin T → d) (Fin T → d) ℂ :=
          push Nz (fun z => rndGrid ϵ (g z))
        have hN' : QAlgorithms.IsPOVM N' := push_povm _ _ hPOVM
        refine ⟨fun w => N' w, hN', ?_⟩
        have hbound : ∀ i : I, f i (fun w => N' w) ≤
            1 - ∑ z with (∀ j, |g z j - PrettyGoodShadow.obs (E j) i.1| ≤ ε / 4),
              (Nz z * tensorPow i.1 T).trace.re := by
          intro i
          have h4 : ε / 4 = ϵ / 2 := by rw [hϵdef]; ring
          rw [h4]
          exact push_failure E hE ϵ hϵ Nz hPOVM g i.1 (hFs i.1 i.2)
        calc ∑ i, π i * f i (fun w => N' w)
            ≤ ∑ i, π i * (1 - ∑ z with (∀ j, |g z j - PrettyGoodShadow.obs (E j) i.1| ≤ ε / 4),
              (Nz z * tensorPow i.1 T).trace.re) :=
              Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hπ.1 i))
          _ = 1 - ∑ i, π i * ∑ z with (∀ j, |g z j - PrettyGoodShadow.obs (E j) i.1| ≤ ε / 4),
              (Nz z * tensorPow i.1 T).trace.re := by
              simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hπ.2]
          _ ≤ β := by linarith)
      exact ⟨N, hNL, fun σ hσ => hNf ⟨σ, hσ⟩⟩
    · obtain ⟨N, hN⟩ := Lset_nonempty (d := d) M ϵ T
      refine ⟨N, hN, fun σ hσ => absurd ⟨σ, hσ⟩ hne⟩
  obtain ⟨N, hNL, hNβ⟩ := hgood
  have hext := DimFreeShadow.Supplement.theorem_5_4 E hE ϵ ε β δ hϵ hϵε hε1 hβ hβδ hδ1 T hT s
    hs0 (min_le_left _ _) (min_le_right _ _) Fs hFs hnet (toPOVM N) hNL hNβ
  exact ⟨toPOVM N, hNL, fun z j => gridValue_mem hϵ z j, hext⟩

end main

end W46

open W46

theorem solution :
    ∃ C : ℝ, ∀ (d : Type) [Fintype d] [DecidableEq d] (M : ℕ), 1 ≤ M →
      ∀ E : Fin M → Matrix d d ℂ, (∀ j, QAlgorithms.IsEffect (E j)) →
      ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
        ∃ T : ℕ, (T : ℝ) ≤ C * ε⁻¹ ^ 2 * Real.log (2 * M) * Real.log (M / δ) ∧
          ∃ (Z : Type) (_ : Fintype Z) (Nz : Z → Matrix (Fin T → d) (Fin T → d) ℂ)
            (g : Z → Fin M → ℝ), IsShadowStrategy E Nz g ε δ := by
  obtain ⟨C₁, hC₁, -, hPGS⟩ := PrettyGoodShadow.theorem_4_2
  refine ⟨64 * C₁ + 10, ?_⟩
  intro d _ _ M hM E hE ε δ hε hε1 hδ hδ1
  set R : ℝ := (64 * C₁ + 10) * ε⁻¹ ^ 2 * Real.log (2 * M) * Real.log (M / δ) with hR
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog2M : 0 < Real.log (2 * M) := Real.log_pos (by linarith)
  have hlogMδ : 0 < Real.log (M / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hεinv : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hε).mpr hε1)
  have hR0 : 0 ≤ R := by positivity
  by_cases hR1 : 1 ≤ R
  · -- enough copies: minimax on a net and extension to all states
    set T : ℕ := ⌊R⌋₊ with hTdef
    have hT1 : 1 ≤ T := Nat.le_floor (by exact_mod_cast hR1)
    have hTR : (T : ℝ) ≤ R := Nat.floor_le hR0
    have hThalf : R / 2 ≤ T := by
      have h1 : R < (T : ℝ) + 1 := Nat.lt_floor_add_one R
      have h2 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      linarith
    refine ⟨T, hTR, ?_⟩
    set β : ℝ := δ ^ 2 with hβdef
    have hβ0 : 0 < β := by positivity
    have hβδ : β < δ := by rw [hβdef]; nlinarith
    have hlogβ : Real.log ((M : ℝ) / β) ≤ 2 * Real.log ((M : ℝ) / δ) := by
      have e : (M : ℝ) / β = ((M : ℝ) / δ) * (1 / δ) := by rw [hβdef]; field_simp
      rw [e, Real.log_mul (by positivity) (by positivity)]
      have : Real.log (1 / δ) ≤ Real.log ((M : ℝ) / δ) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hMr hδ.le)
      linarith
    have hthr : C₁ * Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / β) / (ε / 4) ^ 2 ≤ (T : ℝ) := by
      have e : C₁ * Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / β) / (ε / 4) ^ 2 =
          16 * C₁ * Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / β) * ε⁻¹ ^ 2 := by
        field_simp
        ring
      rw [e]
      have h1 : 16 * C₁ * Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / β) * ε⁻¹ ^ 2 ≤
          16 * C₁ * Real.log (2 * (M : ℝ)) * (2 * Real.log ((M : ℝ) / δ)) * ε⁻¹ ^ 2 := by
        have hp : 0 ≤ 16 * C₁ * Real.log (2 * (M : ℝ)) := by positivity
        have := mul_le_mul_of_nonneg_left hlogβ hp
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h2 : 16 * C₁ * Real.log (2 * (M : ℝ)) * (2 * Real.log ((M : ℝ) / δ)) * ε⁻¹ ^ 2 ≤
          R / 2 := by
        rw [hR]
        have hp : 0 ≤ ε⁻¹ ^ 2 * Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / δ) := by positivity
        nlinarith
      linarith
    have hC : ∀ {L : Type} [Fintype L] (ρ : L → Matrix d d ℂ),
        (∀ x, WildeQIT.IsDensityOperator (ρ x)) →
        ∀ p : L → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
        ∃ (Z : Type) (_ : Fintype Z) (N : Z → Matrix (Fin T → d) (Fin T → d) ℂ)
          (g : Z → Fin M → ℝ), QAlgorithms.IsPOVM N ∧
          1 - β ≤ ∑ x, p x * ∑ z with (∀ i, |g z i - PrettyGoodShadow.obs (E i) (ρ x)| ≤ ε / 4),
            (N z * tensorPow (ρ x) T).trace.re := by
      intro L _ ρ hρ p hp hp1
      exact (hPGS ρ hρ p hp hp1 M hM E (fun i => (hE i).1.1)
        (fun i => effect_norm_le_one (E i) (hE i)) (ε / 4) β (by positivity) hβ0).2 T hthr
    obtain ⟨N, hN⟩ := main_route E hE ε δ β hε hε1 hβ0 hβδ hδ1 T hT1 hC
    exact ⟨Grid M (ε / 2), inferInstance, N, gridValue, hN⟩
  · -- very few copies allowed: then `M = 1` and `δ` is close to `1`
    replace hR1 : R < 1 := lt_of_not_ge hR1
    have hM1 : M = 1 := by
      by_contra hne
      have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
      have hl2 := Real.log_two_gt_d9
      have h1 : 1 < Real.log (2 * M) := by
        have : Real.log 4 ≤ Real.log (2 * M) := Real.log_le_log (by norm_num) (by linarith)
        have e : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      have h2 : 1 / 2 < Real.log (M / δ) := by
        have : Real.log 2 ≤ Real.log (M / δ) := Real.log_le_log (by norm_num) (by
          rw [le_div_iff₀ hδ]; nlinarith)
        linarith
      have hC0 : 10 ≤ 64 * C₁ + 10 := by linarith
      have : 10 * 1 * 1 * (1 / 2) ≤ R := by
        rw [hR]
        apply mul_le_mul _ h2.le (by norm_num) (by positivity)
        apply mul_le_mul _ h1.le (by norm_num) (by positivity)
        exact mul_le_mul hC0 hεinv (by norm_num) (by positivity)
      linarith
    subst hM1
    refine ⟨0, by simpa using hR0, ?_⟩
    apply zero_copy_strategy E hE ε δ hε hε1
    -- `1 - δ ≤ log (1/δ) ≤ ε / 3`
    have hl2 := Real.log_two_gt_d9
    set X : ℝ := Real.log (1 / δ) with hX
    have hRe : R = (64 * C₁ + 10) * Real.log 2 * X * ε⁻¹ ^ 2 := by
      rw [hR, hX]; push_cast; ring_nf
    have hA : 6 ≤ (64 * C₁ + 10) * Real.log 2 := by nlinarith
    have hX0 : 0 ≤ X := by
      rw [hX]; exact Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hXε : (64 * C₁ + 10) * Real.log 2 * X < ε ^ 2 := by
      have h := hR1
      rw [hRe] at h
      have hε2 : 0 < ε ^ 2 := by positivity
      have e : ε⁻¹ ^ 2 * ε ^ 2 = 1 := by field_simp
      have := mul_lt_mul_of_pos_right h hε2
      rw [one_mul, mul_assoc, e, mul_one] at this
      exact this
    have h6X : 6 * X ≤ ε := by
      have : 6 * X ≤ (64 * C₁ + 10) * Real.log 2 * X := mul_le_mul_of_nonneg_right hA hX0
      nlinarith
    have hδX : 1 - δ ≤ X := by
      rw [hX, one_div, Real.log_inv]
      have := Real.log_le_sub_one_of_pos hδ
      linarith
    linarith
