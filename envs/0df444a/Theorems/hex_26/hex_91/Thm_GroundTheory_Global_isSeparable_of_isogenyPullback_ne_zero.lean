-- Prove2me | Theorems.hex_26.hex_91.Thm_GroundTheory_Global_isSeparable_of_isogenyPullback_ne_zero
-- name    : GroundTheory.Global.isSeparable_of_isogenyPullback_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:06:38.718657+00:00
-- url     : https://prove2.me/theorems/2691daae-b81b-5b10-9846-3896d331ed2f
-- title:
--   Global: is Separable of isogeny Pullback ne zero
-- statement:
--   The Global construction uses the is Separable of isogeny Pullback ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialSeparable.lean#L60-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialSeparable.lean#L60-L85

import Mathlib
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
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
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Global.isSeparable_of_isogenyPullback_ne_zero (φ : Isogeny E E')
    (hφ : isogenyPullback φ (invariantDifferential E') ≠ 0) : φ.IsSeparable := by sorry
