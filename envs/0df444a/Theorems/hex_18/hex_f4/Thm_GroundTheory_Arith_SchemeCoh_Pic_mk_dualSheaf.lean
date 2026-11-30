-- Prove2me | Theorems.hex_18.hex_f4.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_dualSheaf
-- name    : GroundTheory.Arith.SchemeCoh.Pic.mk_dualSheaf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:47:42.608556+00:00
-- url     : https://prove2.me/theorems/18f4b01a-f268-4ab1-87fd-1c8cc27f11a6
-- title:
--   Pic: mk dual Sheaf
-- statement:
--   The Pic construction uses the mk dual Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean#L82-L86

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
import Theorems.hex_c7.hex_15.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_dual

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

theorem GroundTheory.Arith.SchemeCoh.Pic.mk_dualSheaf {L : X.Modules} (hL : IsInvertibleSheaf L) :
    mk (dualSheaf L) hL.dual = (mk L hL)⁻¹ := by sorry
