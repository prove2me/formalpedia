-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LinFlat.det_fromRows_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:17:21.883091+00:00
-- url     : https://prove2.me/submissions/f24c7def-36bc-43db-9965-7b2566a544ba

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_0c.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantBoundStatement
import Definitions.hex_f6.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPeriodLinearAlgebra
import Theorems.hex_84.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_det_fromRows_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LinFlat
open Matrix
open scoped ComplexOrder
local notation "HF" => ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm
namespace GlobalTheory.CompanionTheory.Ar.LinFlat
theorem _root_.solution {p q : ℕ} (A C C' : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ)
    (F : Matrix (Fin q) (Fin p ⊕ Fin q) ℂ) (hAF : A * Fᵀ = 0) (hF : F.rank = q)
    (hC : A * Cᵀ = 1) (hC' : A * C'ᵀ = 1) : (fromRows C' F).det = (fromRows C F).det := by
  have hdet := det_fromRows_ne_zero A C F hAF hF hC
  have hU : IsUnit (fromRows C F).det := isUnit_iff_ne_zero.mpr hdet
  have hCA : C * Aᵀ = 1 := by
    have := congrArg Matrix.transpose hC
    simpa [Matrix.transpose_mul] using this
  have hCA' : C' * Aᵀ = 1 := by
    have := congrArg Matrix.transpose hC'
    simpa [Matrix.transpose_mul] using this
  have hFA : F * Aᵀ = 0 := by
    have := congrArg Matrix.transpose hAF
    simpa [Matrix.transpose_mul] using this
  obtain ⟨Z₁, Z₂, hZ⟩ : ∃ (Z₁ : Matrix (Fin p) (Fin p) ℂ) (Z₂ : Matrix (Fin p) (Fin q) ℂ),
      Z₁ * C + Z₂ * F = C' := by
    refine ⟨(C' * (fromRows C F)⁻¹).toCols₁, (C' * (fromRows C F)⁻¹).toCols₂, ?_⟩
    rw [← fromCols_mul_fromRows, fromCols_toCols, Matrix.nonsing_inv_mul_cancel_right _ _ hU]
  have hZ1 : Z₁ = 1 := by
    have := congrArg (fun M => M * Aᵀ) hZ
    simpa [Matrix.add_mul, Matrix.mul_assoc, hCA, hCA', hFA] using this
  subst hZ1
  have hfac : fromRows C' F = fromBlocks 1 Z₂ 0 1 * fromRows C F := by
    rw [fromBlocks_mul_fromRows, hZ]
    simp
  rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁]
  simp
end GlobalTheory.CompanionTheory.Ar.LinFlat
