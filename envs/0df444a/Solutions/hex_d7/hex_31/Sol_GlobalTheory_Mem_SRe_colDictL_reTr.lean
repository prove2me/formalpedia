-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.colDictL_reTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:37:00.003815+00:00
-- url     : https://prove2.me/submissions/7b80da46-bd90-4e2e-bf79-b1b1d7533bb2

import Mathlib
import Definitions.hex_99.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RedivisionStructureEq
import Definitions.hex_e6.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ColDictLReTr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.Forms Formalism.L2.SG.TermOp Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : New D)
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.SRe
theorem _root_.solution {X : HidaSetting D} {u : D.what₂.Word} {F : Forms0 D u} {F' : Forms0 (reD D Z) u} (T : Transport X u F)
    (hy : F'.cls0.y = F.cls0.y) (he : F'.val0.eY = F.val0.eY) (hK : X.LevelSubgroupCharacter) (x : Cu X u hK) :
    colDictL (reX Z X) (reTr Z T hy he) hK x = colDictL X T hK x := by
  funext c z
  show T.J (shP X u x.1 (T.hc c)) (F'.val0.eY z) = T.J (shP X u x.1 (T.hc c)) (F.val0.eY z)
  rw [he]
  rfl
end GlobalTheory.Mem.SRe
