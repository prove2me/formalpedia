-- Prove2me | Theorems.hex_05.hex_ba.Thm_GlobalTheory_LKTrip_mem_uGroup
-- name    : GlobalTheory.LKTrip.mem_uGroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:55:12.886585+00:00
-- url     : https://prove2.me/theorems/05ba763a-bc0a-467c-b840-308bf16ffd50
-- title:
--   LKTrip: mem u Group
-- statement:
--   The LKTrip construction uses the mem u Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L274-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L274-L275

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
variable {S A : Type*} [Ring S] [CommRing A] [Algebra A S]

theorem GlobalTheory.LKTrip.mem_uGroup {σ : S →+* Sᵐᵒᵖ} {x : Sˣ × Aˣ} :
    x ∈ uGroup σ ↔ ((x.1 : Sˣ) : S) * (σ ((x.1 : Sˣ) : S)).unop = algebraMap A S ((x.2 : Aˣ) : A) := by sorry
