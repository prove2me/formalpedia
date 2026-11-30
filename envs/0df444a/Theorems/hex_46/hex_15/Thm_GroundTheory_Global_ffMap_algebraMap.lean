-- Prove2me | Theorems.hex_46.hex_15.Thm_GroundTheory_Global_ffMap_algebraMap
-- name    : GroundTheory.Global.ffMap_algebraMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:09:37.41212+00:00
-- url     : https://prove2.me/theorems/46159587-e90d-566d-8bf5-bba587bdcc70
-- title:
--   Global: ff Map algebra Map
-- statement:
--   The Global construction uses the ff Map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChange.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChange.lean#L28-L32

import Mathlib
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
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
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F') (E : WeierstrassCurve F)

theorem GroundTheory.Global.ffMap_algebraMap (a : F) :
    ffMap σ E (algebraMap F E.toAffine.FunctionField a) =
      algebraMap F' (E.map σ).toAffine.FunctionField (σ a) := by sorry
