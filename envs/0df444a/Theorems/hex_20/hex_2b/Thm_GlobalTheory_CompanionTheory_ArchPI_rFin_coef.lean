-- Prove2me | Theorems.hex_20.hex_2b.Thm_GlobalTheory_CompanionTheory_ArchPI_rFin_coef
-- name    : GlobalTheory.CompanionTheory.ArchPI.rFin_coef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:21:29.604729+00:00
-- url     : https://prove2.me/theorems/202bf902-cf40-548d-8386-148bcf9464f3
-- title:
--   Arch PI: r Fin coef
-- statement:
--   The Arch PI construction uses the r Fin coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ArchimedeanPrincipalSeries.lean#L192-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ArchimedeanPrincipalSeries.lean#L192-L207

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIso
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_d6.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeries
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArchPI
open CompanionTheory.Rg.Fl CompanionTheory.D.gk.admitted

theorem GlobalTheory.CompanionTheory.ArchPI.rFin_coef {K : Type} [Group K] [TopologicalSpace K] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : K →* (H →L[ℂ] H)} (hc : ∀ v, Continuous fun x => σ x v) (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (hS : ∀ k, ∀ x ∈ S, σ k x ∈ S) {s : H} (hs : s ∈ S) (d : ℂ) :
    RFin (fun k => d * ⟪σ k s, s⟫_ℂ) (Module.finrank ℂ S) := by sorry
