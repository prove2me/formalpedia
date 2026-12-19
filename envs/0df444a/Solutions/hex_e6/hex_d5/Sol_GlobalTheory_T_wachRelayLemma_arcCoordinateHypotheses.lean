-- Prove2me | solution 1 for GlobalTheory.T.wachRelayLemma_arcCoordinateHypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T08:20:13.105965+00:00
-- url     : https://prove2.me/submissions/c94a8a8a-d383-4699-8ea4-6b6f8640268b

import Mathlib
import Definitions.hex_f8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachRelayLemmaArcCoordinateHypotheses
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_65.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachRelayLemmaArcCoordinateHypothesesStatement
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_19.hex_e9.Thm_GlobalTheory_NQ_relay_and_arc_inputs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), UnusedSlot80.RelayArcLifting D HW F ∧ UnusedSlot80.AdmArcA D HW F Cm := by
  first | exact @GlobalTheory.NQ.relay_and_arc_inputs | exact GlobalTheory.NQ.relay_and_arc_inputs | (intros; apply GlobalTheory.NQ.relay_and_arc_inputs <;> assumption)
end _root_.GlobalTheory.T
