-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.card_quadRoots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:34:25.074034+00:00
-- url     : https://prove2.me/submissions/645d0038-ba23-453a-aee3-e36b63a65ba4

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
theorem _root_.solution {a b c : k} (ha : a ≠ 0) : (quadRoots a b c).card ≤ 2 :=
  calc (quadRoots a b c).card ≤ Multiset.card (C a * X ^ 2 + C b * X + C c).roots := by
        unfold quadRoots; exact Multiset.toFinset_card_le _
    _ ≤ _ := card_roots' _
    _ = 2 := natDegree_quadratic ha
end GroundTheory.Arith.Abelian
