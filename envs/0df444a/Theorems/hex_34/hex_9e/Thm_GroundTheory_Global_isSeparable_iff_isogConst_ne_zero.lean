-- Prove2me | Theorems.hex_34.hex_9e.Thm_GroundTheory_Global_isSeparable_iff_isogConst_ne_zero
-- name    : GroundTheory.Global.isSeparable_iff_isogConst_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:30:05.086997+00:00
-- url     : https://prove2.me/theorems/349eeedd-7a4e-55c3-99b1-24730580f4ca
-- title:
--   Global: is Separable iff isog Const ne zero
-- statement:
--   The Global construction uses the is Separable iff isog Const ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstant.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstant.lean#L110-L113

import Mathlib
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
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
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Global.isSeparable_iff_isogConst_ne_zero (φ : Isogeny E E') :
    φ.IsSeparable ↔ isogConst φ ≠ 0 := by sorry
