-- Prove2me | Theorems.hex_26.hex_76.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_tensor
-- name    : GroundTheory.Arith.SchemeCoh.Pic.mk_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:18:06.952845+00:00
-- url     : https://prove2.me/theorems/26766359-d240-5927-aca4-82345d931e9f
-- title:
--   Pic: mk tensor
-- statement:
--   The Pic construction uses the mk tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean#L71-L75

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
import Theorems.hex_83.hex_c4.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TopologicalSpace
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable (X : Scheme.{u})
variable {X}
open GroundTheory.Arith.SchemeCoh.Pic

theorem GroundTheory.Arith.SchemeCoh.Pic.mk_tensor {L M : X.Modules} (hL : IsInvertibleSheaf L) (hM : IsInvertibleSheaf M) :
    mk (L ⊗ M) (hL.tensor hM) = mk L hL * mk M hM := by sorry
