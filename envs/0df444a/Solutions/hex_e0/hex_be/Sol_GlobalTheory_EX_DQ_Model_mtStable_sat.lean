-- Prove2me | solution 1 for GlobalTheory.EX.DQ.Model.mtStable_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:39:19.930774+00:00
-- url     : https://prove2.me/submissions/7014490e-cbad-47e6-930a-77d133951524

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Theorems.hex_29.hex_ab.Thm_GlobalTheory_EX_DQ_Model_sat_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ GlobalTheory.EX.DQ.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB NumberField
namespace GlobalTheory.EX.DQ.Model
theorem _root_.solution (D : D7) : MtStableAt (satRec D) :=
  fun (μ : D.what₂.Tup) a y hy => sat_stable D.what₂.embLL (D.what₂.Mtilde μ) a y hy
end GlobalTheory.EX.DQ.Model
