-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LinFlat.eq_zero_of_vecMul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:31:15.9453+00:00
-- url     : https://prove2.me/submissions/fd38c5c9-e7eb-492a-85c6-f6ea832ea054

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_0c.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantBoundStatement
import Definitions.hex_f6.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPeriodLinearAlgebra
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
theorem _root_.solution {q : ℕ} {κ : Type*} [Fintype κ]
    (F : Matrix (Fin q) κ ℂ) (hF : F.rank = q) (y : Fin q → ℂ) (hy : y ᵥ* F = 0) : y = 0 := by
  have hFt : Fᵀ.rank = q := by rw [Matrix.rank_transpose, hF]
  have hk : LinearMap.ker Fᵀ.mulVecLin = ⊥ := by
    have h0 := LinearMap.finrank_range_add_finrank_ker Fᵀ.mulVecLin
    have h1 : Module.finrank ℂ (LinearMap.range Fᵀ.mulVecLin) = q := hFt
    rw [h1] at h0
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h0
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hm : y ∈ LinearMap.ker Fᵀ.mulVecLin := by
    simp [Matrix.mulVec_transpose, hy]
  rw [hk] at hm
  simpa using hm
end GlobalTheory.CompanionTheory.Ar.LinFlat
