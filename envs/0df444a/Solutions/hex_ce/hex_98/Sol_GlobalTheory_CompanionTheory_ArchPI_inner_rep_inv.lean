-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ArchPI.inner_rep_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:31.771605+00:00
-- url     : https://prove2.me/submissions/74639367-008e-4305-b8ee-e7f8439ea04b

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIso
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_d6.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeries
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_CompanionTheory_ArchPI_inner_rep
import Theorems.hex_46.hex_69.Thm_GlobalTheory_CompanionTheory_ArchPI_rep_inv_apply
import Theorems.hex_94.hex_5c.Thm_GlobalTheory_SchurOrth_inner_rep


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
variable {K : Type} [Group K] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.CompanionTheory.ArchPI
theorem _root_.solution {σ : K →* (H →L[ℂ] H)} (hiso : ∀ g v, ‖σ g v‖ = ‖v‖) (k : K) (a b : H) :
    ⟪σ k⁻¹ a, b⟫_ℂ = ⟪a, σ k b⟫_ℂ := by
  rw [← inner_rep hiso k (σ k⁻¹ a) b, rep_inv_apply]
end GlobalTheory.CompanionTheory.ArchPI
