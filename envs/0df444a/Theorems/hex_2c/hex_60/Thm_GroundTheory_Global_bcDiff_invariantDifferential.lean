-- Prove2me | Theorems.hex_2c.hex_60.Thm_GroundTheory_Global_bcDiff_invariantDifferential
-- name    : GroundTheory.Global.bcDiff_invariantDifferential
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:00.790626+00:00
-- url     : https://prove2.me/theorems/2c606bcf-c8df-50e8-aaac-551228f2b5b8
-- title:
--   Global: bc Diff invariant Differential
-- statement:
--   The Global construction uses the bc Diff invariant Differential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L213-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L213-L216

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable [DecidableEq F'] {E} {E' : WeierstrassCurve F}
variable (E)

theorem GroundTheory.Global.bcDiff_invariantDifferential :
    bcDiff (F' := F') E (invariantDifferential E) = invariantDifferential (E.baseChange F') := by sorry
