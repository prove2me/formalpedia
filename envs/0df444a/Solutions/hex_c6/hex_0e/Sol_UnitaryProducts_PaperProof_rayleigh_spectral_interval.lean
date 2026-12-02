-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rayleigh_spectral_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:14:49.197621+00:00
-- url     : https://prove2.me/submissions/0841508b-bf88-44f1-8f0d-2b7fe61408ad

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f9.hex_25.Thm_UnitaryProducts_norm_sq_sum_smul_eq
public import Theorems.hex_77.hex_3b.Thm_UnitaryProducts_re_inner_sum_smul_eq
public import Theorems.hex_ee.hex_5e.Thm_UnitaryProducts_toEuclideanCLM_eigenvectorBasis
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) {a b : ℝ}
    (hev : ∀ p, hA.eigenvalues p ∈ Icc a b) (x : EuclideanSpace ℂ (Fin d)) :
    a * ‖x‖ ^ 2 ≤ (⟪x, 𝒯 A x⟫_ℂ).re ∧
    (⟪x, 𝒯 A x⟫_ℂ).re ≤ b * ‖x‖ ^ 2 := by
  classical
  let c := (hA.eigenvectorBasis.repr x).ofLp
  have hrep : ∑ p, c p • hA.eigenvectorBasis p = x := hA.eigenvectorBasis.sum_repr x
  have hnorm := norm_sq_sum_smul_eq hA.eigenvectorBasis.orthonormal c
  have hinner := re_inner_sum_smul_eq hA.eigenvectorBasis.orthonormal
    (toEuclideanCLM_eigenvectorBasis hA) c
  rw [hrep] at hnorm hinner
  simp only [RCLike.re_to_complex] at hinner
  rw [hinner, hnorm, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hev p).1 (sq_nonneg _),
    Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hev p).2 (sq_nonneg _)⟩
end UnitaryProducts.PaperProof
