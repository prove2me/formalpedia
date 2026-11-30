-- Prove2me | Theorems.hex_06.hex_78.Thm_GroundTheory_Global_map_bcEmb_genericPoint
-- name    : GroundTheory.Global.map_bcEmb_genericPoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:53:10.437674+00:00
-- url     : https://prove2.me/theorems/06783ff1-6952-4acf-a75d-24806091169b
-- title:
--   Global: map bc Emb generic Point
-- statement:
--   The Global construction uses the map bc Emb generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L35-L39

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

theorem GroundTheory.Global.map_bcEmb_genericPoint [DecidableEq F'] :
    Point.map (bcEmb (F' := F') E) (genericPoint E) =
      (genericPoint (E.baseChange F') :
        (E.baseChange (E.baseChange F').toAffine.FunctionField).toAffine.Point) := by sorry
