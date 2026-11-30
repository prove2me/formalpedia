-- Prove2me | Theorems.hex_0e.hex_17.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_unit
-- name    : GroundTheory.Arith.SchemeCoh.Pic.mk_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:46.702308+00:00
-- url     : https://prove2.me/theorems/0e171d76-9c79-4cf3-ab57-3abea9b05945
-- title:
--   Pic: mk unit
-- statement:
--   The Pic construction uses the mk unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean#L77-L80

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
import Theorems.hex_65.hex_d9.Thm_GroundTheory_Arith_SchemeCoh_isInvertibleSheaf_unit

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

theorem GroundTheory.Arith.SchemeCoh.Pic.mk_unit : mk (𝟙_ X.Modules) isInvertibleSheaf_unit = 1 := by sorry
