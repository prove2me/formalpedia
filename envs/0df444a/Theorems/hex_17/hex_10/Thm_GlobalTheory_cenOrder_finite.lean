-- Prove2me | Theorems.hex_17.hex_10.Thm_GlobalTheory_cenOrder_finite
-- name    : GlobalTheory.cenOrder_finite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:38.961862+00:00
-- url     : https://prove2.me/theorems/1710a703-39cd-5507-b1a2-24fb218bcbfc
-- title:
--   Global Theory: cen Order finite
-- statement:
--   The Global Theory construction uses the cen Order finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CenOrderFinite.lean#L8-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CenOrderFinite.lean#L8-L54

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_08.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenOrderFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.LKInvGood
open GlobalTheory

theorem GlobalTheory.cenOrder_finite : ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime],
    Module.Finite ℤ_[ℓ] (cenOrder ℓ F) := by sorry
