-- Prove2me | Theorems.hex_24.hex_e0.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_eq_one_iff
-- name    : GroundTheory.Arith.SchemeCoh.Pic.mk_eq_one_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:47:26.391061+00:00
-- url     : https://prove2.me/theorems/24e0180b-c608-4874-bbab-6ac5dd88d594
-- title:
--   Pic: mk eq one iff
-- statement:
--   The Pic construction uses the mk eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean#L88-L90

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

theorem GroundTheory.Arith.SchemeCoh.Pic.mk_eq_one_iff {L : X.Modules} (hL : IsInvertibleSheaf L) :
    mk L hL = 1 ↔ Nonempty (L ≅ 𝟙_ X.Modules) := by sorry
