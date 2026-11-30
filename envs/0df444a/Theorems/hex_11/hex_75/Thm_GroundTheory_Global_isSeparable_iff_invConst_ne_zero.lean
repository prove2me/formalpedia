-- Prove2me | Theorems.hex_11.hex_75.Thm_GroundTheory_Global_isSeparable_iff_invConst_ne_zero
-- name    : GroundTheory.Global.isSeparable_iff_invConst_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:01:44.988936+00:00
-- url     : https://prove2.me/theorems/11757e4e-c4cf-5091-90ec-7ebef0c2cd77
-- title:
--   Global: is Separable iff inv Const ne zero
-- statement:
--   The Global construction uses the is Separable iff inv Const ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstantField.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstantField.lean#L144-L147

import Mathlib
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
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
variable {F : Type u} [Field F]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Global.isSeparable_iff_invConst_ne_zero (φ : Isogeny E E') :
    φ.IsSeparable ↔ invConst φ ≠ 0 := by sorry
