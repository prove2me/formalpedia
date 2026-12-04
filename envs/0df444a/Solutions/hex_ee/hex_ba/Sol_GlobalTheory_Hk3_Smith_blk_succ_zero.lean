-- Prove2me | solution 1 for GlobalTheory.Hk3.Smith.blk_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:33:08.041066+00:00
-- url     : https://prove2.me/submissions/22eadab2-58bd-4a0f-9d46-38e97b5936f6

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.Smith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.Hk3.Smith
theorem _root_.solution {m n : ℕ} (a : L) (A : Matrix (Fin m) (Fin n) L) (i : Fin m) :
    blk a A i.succ 0 = 0 := rfl
end GlobalTheory.Hk3.Smith
