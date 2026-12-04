-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.Volume.blockU_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:24.829579+00:00
-- url     : https://prove2.me/submissions/91e1d66e-ada9-4109-a1af-28057b843112

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitary
import Theorems.hex_53.hex_27.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_blockHom_injective
import Theorems.hex_78.hex_2b.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_blockU_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
open GlobalTheory
open GlobalTheory.WeylCell
open GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory.WeylCell.WeylUnipotentShell.Volume
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.WeylCell.WeylUnipotentShell.Volume
theorem _root_.solution (σ : L →+* L) (A : Fin n) (hA : A.rev.val = A.val + 2) :
    Function.Injective (blockU σ A hA) := fun u w h =>
  Subtype.ext (Subtype.ext (Units.ext (blockHom_injective (three A hA)
    (by rw [← blockU_val, ← blockU_val, h]))))
end GlobalTheory.WeylCell.WeylUnipotentShell.Volume
