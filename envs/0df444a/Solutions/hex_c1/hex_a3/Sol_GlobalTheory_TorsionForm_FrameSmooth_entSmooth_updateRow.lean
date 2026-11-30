-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameSmooth.entSmooth_updateRow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:25:00.779218+00:00
-- url     : https://prove2.me/submissions/784eb64e-4d46-4a71-a7a4-dbf9779ed18f

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
namespace GlobalTheory.TorsionForm.FrameSmooth
theorem _root_.solution {m : ℕ} {f : E → Matrix (Fin m) (Fin m) ℂ} (hf : EntSmooth f B)
    (j : Fin m) (c : Fin m → ℂ) : EntSmooth (fun b => (f b).updateRow j c) B := by
  intro i k
  by_cases h : i = j
  · subst h; simpa using contDiffOn_const
  · simpa [Matrix.updateRow_ne h] using hf i k
end GlobalTheory.TorsionForm.FrameSmooth
