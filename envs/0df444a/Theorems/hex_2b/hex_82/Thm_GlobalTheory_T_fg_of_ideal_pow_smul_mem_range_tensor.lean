-- Prove2me | Theorems.hex_2b.hex_82.Thm_GlobalTheory_T_fg_of_ideal_pow_smul_mem_range_tensor
-- name    : GlobalTheory.T.fg_of_ideal_pow_smul_mem_range_tensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:23:03.08137+00:00
-- url     : https://prove2.me/theorems/2b828b56-66f1-4082-9320-c8fa44c29a24
-- title:
--   T: fg of ideal pow smul mem range tensor
-- statement:
--   The T construction uses the fg of ideal pow smul mem range tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FgOfSaturatedIdealPowerIntoImageStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FgOfSaturatedIdealPowerIntoImageStatement.lean#L7-L8

import Mathlib
import Definitions.hex_06.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgOfSaturatedIdealPowerIntoImage
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_cb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgOfSaturatedIdealPowerIntoImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fg_of_ideal_pow_smul_mem_range_tensor : ∀ (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] (I : Ideal S), (∀ (k : ℕ) (c : FractionRing S), (∀ a ∈ I ^ k, IsLocalization.IsInteger S (a • c)) → IsLocalization.IsInteger S c) → ∀ (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M] (N : Submodule S (FractionRing S ⊗[S] M)), (∀ z ∈ N, ∃ k : ℕ, ∀ a ∈ I ^ k, a • z ∈ LinearMap.range (TensorProduct.mk S (FractionRing S) M 1)) → N.FG := by sorry
