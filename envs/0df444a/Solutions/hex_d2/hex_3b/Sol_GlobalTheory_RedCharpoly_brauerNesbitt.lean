-- Prove2me | solution 1 for GlobalTheory.RedCharpoly.brauerNesbitt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:07.399058+00:00
-- url     : https://prove2.me/submissions/80b79e8c-e09d-4820-92d0-a6e7a9736f4f

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_c5.hex_76.Thm_GlobalTheory_T_brauer_nesbitt_semisimple_matrix_representations
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly
variable {k G : Type} [Field k] [Group G]
namespace GlobalTheory.RedCharpoly
theorem _root_.solution : GlobalTheory.ConstituentsCompare.BrauerNesbitt := by
  intro Γ k _ _ a ρ ρ' h h' hc
  obtain ⟨P, hP⟩ := GlobalTheory.T.brauer_nesbitt_semisimple_matrix_representations a ((Units.coeHom _).comp ρ) ((Units.coeHom _).comp ρ')
    (fun W hW => (h W hW).imp fun _ h => ⟨h.2, h.1⟩) (fun W hW => (h' W hW).imp fun _ h => ⟨h.2, h.1⟩) hc
  refine ⟨P, fun g => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  exact Units.ext (hP g).symm
end GlobalTheory.RedCharpoly
