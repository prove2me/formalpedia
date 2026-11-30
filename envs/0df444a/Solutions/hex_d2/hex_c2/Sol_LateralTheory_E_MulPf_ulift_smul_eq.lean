-- Prove2me | solution 1 for LateralTheory.E.MulPf.ulift_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:15.183275+00:00
-- url     : https://prove2.me/submissions/f58214a3-cac4-45b5-8970-7d84c0a242ff

import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MulPf
namespace LateralTheory.E.MulPf
theorem _root_.solution {q : ℕ} {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M] (c : ULift.{1} (ZMod q)) (v : M) :
    c • v = ((c.down.cast : ℤ)) • v := by
  have hc : c = (((c.down.cast : ℤ)) : ULift.{1} (ZMod q)) := ULift.ext _ _ (by
    show c.down = ((c.down.cast : ℤ) : ULift.{1} (ZMod q)).down
    exact (ZMod.intCast_zmod_cast c.down).symm)
  conv_lhs => rw [hc]
  exact Int.cast_smul_eq_zsmul _ _ _
end LateralTheory.E.MulPf
