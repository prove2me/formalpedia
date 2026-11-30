-- Prove2me | Theorems.hex_0e.hex_ed.Thm_GroundTheory_Arith_SchemeCoh_divisorSections_apply_eq
-- name    : GroundTheory.Arith.SchemeCoh.divisorSections_apply_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:22:01.46999+00:00
-- url     : https://prove2.me/theorems/0eedca2b-5996-4437-bdc1-be22f3655b67
-- title:
--   Scheme Coh: divisor Sections apply eq
-- statement:
--   The Scheme Coh construction uses the divisor Sections apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheaf.lean#L169-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheaf.lean#L169-L175

import Mathlib
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

theorem GroundTheory.Arith.SchemeCoh.divisorSections_apply_eq (D : WeilDivisor X) {V : X.Opens} (t : divisorSections D V)
    (y z : V) : t.1 y = t.1 z := by sorry
