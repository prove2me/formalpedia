-- Prove2me | solution 1 for CVQKD.Resolution.exists_bound_mixed_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:12.213729+00:00
-- url     : https://prove2.me/submissions/7db15698-3a06-421a-81bb-a4b0d1bd5113

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_3e.hex_3b.Thm_CVQKD_Resolution_isBounded_matrixBall
import Theorems.hex_87.hex_e9.Thm_CVQKD_Resolution_mixed_det_ne_zero
import Mathlib.Topology.Order.Compact

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open Set Matrix Topology Filter
namespace CVQKD.Resolution
open CVQKD.Fock

/-- Boundary points of the actual open matrix ball have a positive semidefinite defect. -/
private theorem posSemidef_defect_of_mem_closure {Z : ParameterMatrix}
    (hZ : Z ∈ closure matrixBall) : (1 - Z * Zᴴ).PosSemidef := by
  let S : Set ParameterMatrix :=
    {Z | ∀ v : Fin 2 → ℂ, 0 ≤ star v ⬝ᵥ ((1 - Z * Zᴴ) *ᵥ v)}
  have hS : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const (by fun_prop)
  have hsub : matrixBall ⊆ S := by
    intro A hA v
    exact hA.posSemidef.dotProduct_mulVec_nonneg v
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_conjTranspose_self Z))
    (hS.closure_subset (closure_mono hsub hZ))

/-- Every real contraction by 0≤t<1 sends the closed ball into the strict ball. -/
private theorem smul_mem_matrixBall_of_mem_closure {Z : ParameterMatrix}
    (hZ : Z ∈ closure matrixBall) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t • Z ∈ matrixBall := by
  have hpos : 0 < 1 - t^2 := by nlinarith
  have hdef := (Matrix.PosDef.one.smul hpos).add_posSemidef
    ((posSemidef_defect_of_mem_closure hZ).smul (sq_nonneg t))
  change (1 - (t • Z) * (t • Z)ᴴ).PosDef
  convert hdef using 1
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← pow_two, smul_sub, sub_smul, one_smul]
  module

/-- Openness gives room to expand any fixed strict parameter by a real factor >1. -/
private theorem exists_smul_mem_matrixBall_gt_one (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    ∃ t : ℝ, 1 < t ∧ t • A ∈ matrixBall := by
  have hcont : Continuous (fun t : ℝ => t • A) := continuous_id.smul continuous_const
  have he : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), t • A ∈ matrixBall :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_matrixBall.mem_nhds (by simpa using hA))
  have he' : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), t • A ∈ matrixBall :=
    he.filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), 1 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hball⟩ := (hi.and he').exists
  exact ⟨t, ht, hball⟩

/-- Fixing one strict parameter excludes determinant poles even on the full
compact closure of the other parameter's ball. -/
private theorem mixed_det_ne_zero_on_closure (A : ParameterMatrix) (hA : A ∈ matrixBall)
    (Z : ParameterMatrix) (hZ : Z ∈ closure matrixBall) :
    (1 - Aᴴ * Z).det ≠ 0 := by
  obtain ⟨t, ht, hAt⟩ := exists_smul_mem_matrixBall_gt_one A hA
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hZt := smul_mem_matrixBall_of_mem_closure hZ (inv_nonneg.mpr ht0.le)
    (inv_lt_one_of_one_lt₀ ht)
  have h := mixed_det_ne_zero (t • A) (t⁻¹ • Z) hAt hZt
  simpa only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] using h

/-- The closed matrix ball is compact in ordinary entry coordinates. -/
private theorem isCompact_closure_matrixBall : IsCompact (closure matrixBall) :=
  isBounded_matrixBall.isCompact_closure

/-- The actual rational kernel is continuous on the entire compact closure
when its first argument is fixed strictly inside the ball. -/
private theorem continuousOn_mixed_kernel_closure (n : ℕ) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) :
    ContinuousOn (fun Z : ParameterMatrix => ((1 - Aᴴ * Z).det)⁻¹ ^ n)
      (closure matrixBall) := by
  apply ContinuousOn.pow
  apply ContinuousOn.inv₀
  · exact (continuous_const.sub (continuous_const.matrix_mul continuous_id)).matrix_det.continuousOn
  · exact mixed_det_ne_zero_on_closure A hA

/-- A finite bound for a fixed interior parameter,
uniform over the other parameter and its boundary. -/
private theorem exists_bound_mixed_kernel_closure (n : ℕ) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) :
    ∃ C : ℝ, ∀ Z ∈ closure matrixBall, ‖((1 - Aᴴ * Z).det)⁻¹ ^ n‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_closure_matrixBall.bddAbove_image
    (continuousOn_mixed_kernel_closure n A hA).norm
  exact ⟨C, fun Z hZ => hC ⟨Z, hZ, rfl⟩⟩
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open Set Matrix Topology Filter
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) :
    ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖((1 - Aᴴ * Z).det)⁻¹ ^ n‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_mixed_kernel_closure n A hA
  exact ⟨C, fun Z hZ => hC Z (subset_closure hZ)⟩
