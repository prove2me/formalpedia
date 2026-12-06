-- Prove2me | Theorems.hex_1e.hex_f6.Thm_GlobalTheory_T_schwartz_tensor_left_factor
-- name    : GlobalTheory.T.schwartz_tensor_left_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:36:41.67914+00:00
-- url     : https://prove2.me/theorems/1ef67020-0249-51dd-98c0-94f961ee9dcb
-- title:
--   T: schwartz tensor left factor
-- statement:
--   The T construction uses the schwartz tensor left factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTensorLeftFactorStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTensorLeftFactorStatement.lean#L5-L6

import Mathlib
import Definitions.hex_12.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTensorLeftFactor
import Mathlib
import Definitions.hex_d9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTensorLeftFactorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_tensor_left_factor : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (κ κ' : Type) [Fintype κ] [Fintype κ'] (f₁ : SchwartzMap (κ → V) ℂ), ∃ T : SchwartzMap (κ' → V) ℂ →L[ℂ] SchwartzMap (κ ⊕ κ' → V) ℂ, ∀ f x, T f x = f₁ (x ∘ Sum.inl) * f (x ∘ Sum.inr) := by sorry
