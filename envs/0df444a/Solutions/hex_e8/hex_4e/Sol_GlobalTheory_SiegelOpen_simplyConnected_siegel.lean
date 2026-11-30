-- Prove2me | solution 1 for GlobalTheory.SiegelOpen.simplyConnected_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:37.813601+00:00
-- url     : https://prove2.me/submissions/cdabcae7-bc29-4cc5-9a6f-47af4d5bb879

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
import Theorems.hex_ca.hex_ec.Thm_GlobalTheory_SiegelOpen_convex_siegel
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_SiegelOpen_siegel_nonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SiegelOpen
open GlobalTheory
namespace GlobalTheory.SiegelOpen
theorem _root_.solution (g : ℕ) : SimplyConnectedSpace (siegel g) := by
  haveI := (convex_siegel g).contractibleSpace (siegel_nonempty g)
  infer_instance
end GlobalTheory.SiegelOpen
