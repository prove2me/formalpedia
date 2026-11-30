-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit.ip_eigComp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:43.398884+00:00
-- url     : https://prove2.me/submissions/97a76f3d-8bfe-488f-be70-acda9d5ffc5e

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_38.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomialStatement
import Definitions.hex_bd.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentSpanRelIndexCriterion
import Theorems.hex_0f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_add_left
import Theorems.hex_0b.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_smul_left
import Theorems.hex_17.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_ip_zero_left
import Theorems.hex_52.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_eigComp_adjoint
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoSplit_eigComp_mem_span
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_55.hex_2f.Thm_LevelTowerAlt_ip_zero_left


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
theorem _root_.solution (I : Submodule (𝓞 E) Λ) (s : 𝓞 E →+* ℂ) {z : Fin g → ℂ}
    (hz : ∀ x ∈ I, R.ip (R.P x) z = 0) {u : Fin g → ℂ}
    (hu : u ∈ Submodule.span ℂ (R.P '' (I : Set Λ))) : R.ip u (eigComp R.B s z) = 0 := by
  have hspan : ∀ v ∈ Submodule.span ℂ (R.P '' (I : Set Λ)), R.ip v z = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact hz w hw
    | zero => exact ip_zero_left R z
    | add x x' _ _ hx hx' => rw [ip_add_left, hx, hx', add_zero]
    | smul c x _ hx => rw [ip_smul_left, hx, mul_zero]
  rw [eigComp_adjoint]
  exact hspan _ (eigComp_mem_span R I s hu)
end GlobalTheory.CompanionTheory.Ar.Cusp.IsoSplit
