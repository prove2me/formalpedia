-- Prove2me | Theorems.hex_1a.hex_0b.Thm_GroundTheory_Global_isogBaseChange_val
-- name    : GroundTheory.Global.isogBaseChange_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:50:30.199617+00:00
-- url     : https://prove2.me/theorems/1a0bca73-b9b8-4880-8f05-22bf7d7e38b0
-- title:
--   Global: isog Base Change val
-- statement:
--   The Global construction uses the isog Base Change val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L147-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L147-L148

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
variable [DecidableEq F'] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Global.isogBaseChange_val (φ : Isogeny E E') :
    (isogBaseChange (F' := F') φ).1 = Point.map (W' := E') (bcEmb (F' := F') E) φ.1 := by sorry
