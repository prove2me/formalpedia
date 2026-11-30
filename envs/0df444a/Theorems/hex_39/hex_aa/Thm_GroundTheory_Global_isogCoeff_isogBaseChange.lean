-- Prove2me | Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_isogCoeff_isogBaseChange
-- name    : GroundTheory.Global.isogCoeff_isogBaseChange
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:50:09.182574+00:00
-- url     : https://prove2.me/theorems/39aa44b0-cc0f-5d02-bb4b-dccad82a5b30
-- title:
--   Global: isog Coeff isog Base Change
-- statement:
--   The Global construction uses the isog Coeff isog Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L226-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L226-L230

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
variable [E'.IsElliptic]

theorem GroundTheory.Global.isogCoeff_isogBaseChange (φ : Isogeny E E') :
    isogCoeff (isogBaseChange (F' := F') φ) = bcEmb (F' := F') E (isogCoeff φ) := by sorry
