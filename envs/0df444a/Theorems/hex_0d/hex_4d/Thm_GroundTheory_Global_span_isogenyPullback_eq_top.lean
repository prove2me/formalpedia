-- Prove2me | Theorems.hex_0d.hex_4d.Thm_GroundTheory_Global_span_isogenyPullback_eq_top
-- name    : GroundTheory.Global.span_isogenyPullback_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:06:37.28812+00:00
-- url     : https://prove2.me/theorems/0d4d4f26-01e6-5511-8376-6a56ed580a91
-- title:
--   Global: span isogeny Pullback eq top
-- statement:
--   The Global construction uses the span isogeny Pullback eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialSeparable.lean#L20-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialSeparable.lean#L20-L49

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

theorem GroundTheory.Global.span_isogenyPullback_eq_top (φ : Isogeny E E') (hφ : φ.IsSeparable) :
    Submodule.span E.toAffine.FunctionField {isogenyPullback φ (invariantDifferential E')} = ⊤ := by sorry
