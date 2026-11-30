-- Prove2me | Theorems.hex_2c.hex_b9.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_eq_mk_iff
-- name    : GroundTheory.Arith.SchemeCoh.Pic.mk_eq_mk_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:16:36.605433+00:00
-- url     : https://prove2.me/theorems/2cb9ca0e-26d4-44f4-b5b8-9330e7fff5df
-- title:
--   Pic: mk eq mk iff
-- statement:
--   The Pic construction uses the mk eq mk iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean#L55-L64

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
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

theorem GroundTheory.Arith.SchemeCoh.Pic.mk_eq_mk_iff {L M : X.Modules} (hL : IsInvertibleSheaf L) (hM : IsInvertibleSheaf M) :
    mk L hL = mk M hM ↔ Nonempty (L ≅ M) := by sorry
