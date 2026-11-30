-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.card_cubicRoots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:35:18.884868+00:00
-- url     : https://prove2.me/submissions/6914a554-e23a-4388-99c0-1c68ea0c8146

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {k : Type*} [Field k] [DecidableEq k]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {a b c d : k} (ha : a ≠ 0) : (cubicRoots a b c d).card ≤ 3 :=
  calc (cubicRoots a b c d).card ≤
        Multiset.card (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).roots := by
        unfold cubicRoots; exact Multiset.toFinset_card_le _
    _ ≤ _ := card_roots' _
    _ = 3 := natDegree_cubic ha
end GroundTheory.Arith.Abelian
