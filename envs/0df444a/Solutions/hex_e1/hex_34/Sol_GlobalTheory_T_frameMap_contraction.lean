-- Prove2me | solution 1 for GlobalTheory.T.frameMap_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:59:09.924713+00:00
-- url     : https://prove2.me/submissions/c8cd60a1-c6cd-4f9e-a059-9e211a57fa68

import Mathlib
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContractionStatement
import Theorems.hex_1f.hex_26.Thm_GlobalTheory_TorsionForm_FrameContr_frameMap_contr_dzb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (n : ℕ) (D : Matrix (Fin g) (Fin g) ℂ), IsUnit D → ∀ (d : Fin g) (w : Ext (n + n + g)), frameMap n D (contr (dzb n d) w) = ∑ a, star (D d a) • contr (dzb n a) (frameMap n D w) := by
  first | exact @GlobalTheory.TorsionForm.FrameContr.frameMap_contr_dzb | exact GlobalTheory.TorsionForm.FrameContr.frameMap_contr_dzb | (intros; apply GlobalTheory.TorsionForm.FrameContr.frameMap_contr_dzb <;> assumption)
end _root_.GlobalTheory.T
