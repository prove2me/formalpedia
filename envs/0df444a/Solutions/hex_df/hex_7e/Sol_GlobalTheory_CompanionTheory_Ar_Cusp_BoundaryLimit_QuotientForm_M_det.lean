-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm.M_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:03:25.933992+00:00
-- url     : https://prove2.me/submissions/8eb994c0-ec71-4e51-a266-ea4d986e4673

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_be.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIntPreimageOfOrthogonalKernelStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_f4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQContinuousAtAndLocalSolution
import Theorems.hex_12.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_pr_mul_M
import Theorems.hex_e2.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_one_sub_mul_M
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
local notation "κ[" R "]" => Matrix.map R (fun x : ℝ => (x : ℂ))
variable {g : ℕ} {Pr : Matrix (Fin g) (Fin g) ℝ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
theorem _root_.solution {Y : Matrix (Fin g) (Fin g) ℝ} (h2 : Pr * Pr = Pr) (hT : Prᵀ = Pr)
    (h : ∀ v, Pr *ᵥ v = v → v ⬝ᵥ Y *ᵥ v = 0 → v = 0) : (Pr * Y * Pr + (1 - Pr)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : (1 - Pr) *ᵥ v = 0 := by
    rw [← one_sub_mul_M h2 Y, ← Matrix.mulVec_mulVec, hMv, mulVec_zero]
  have hPv : Pr *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
    exact h1.symm
  have h3 : (Pr * Y * Pr) *ᵥ v = 0 := by
    rw [← pr_mul_M h2 Y, ← Matrix.mulVec_mulVec, hMv, mulVec_zero]
  refine hv (h v hPv ?_)
  have h4 : v ⬝ᵥ (Pr * Y * Pr) *ᵥ v = v ⬝ᵥ Y *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hT, hPv]
  rw [← h4, h3, dotProduct_zero]
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
