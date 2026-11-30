-- Prove2me | solution 1 for GlobalTheory.TorCls.AtP.conjW_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:27:25.419386+00:00
-- url     : https://prove2.me/submissions/0a7ec84b-deeb-4031-bbe8-1e1c14e44ca9

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TorCls.AtP
theorem _root_.solution (G : HTGroup p) (X : (ℚ_[p] ⊗[ℚ] G.C)ˣ) : Function.Injective (conjW G X) := by
  intro a b h
  have hh := Prod.ext_iff.1 h
  refine Prod.ext hh.1 (funext fun w => ?_)
  have := congrFun hh.2 w
  change Units.map ((G.locW w).toRingHom.toMonoidHom) X * a.2 w * (Units.map ((G.locW w).toRingHom.toMonoidHom) X)⁻¹ =
    Units.map ((G.locW w).toRingHom.toMonoidHom) X * b.2 w * (Units.map ((G.locW w).toRingHom.toMonoidHom) X)⁻¹ at this
  exact mul_left_cancel (mul_right_cancel this)
end GlobalTheory.TorCls.AtP
