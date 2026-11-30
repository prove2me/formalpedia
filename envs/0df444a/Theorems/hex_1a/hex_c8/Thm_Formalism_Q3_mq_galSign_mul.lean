-- Prove2me | Theorems.hex_1a.hex_c8.Thm_Formalism_Q3_mq_galSign_mul
-- name    : Formalism.Q3.mq_galSign_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T10:18:35.119138+00:00
-- url     : https://prove2.me/theorems/1ac816d5-6cb1-484f-800c-e9c49eb1cbf2
-- title:
--   Q3: mq gal Sign mul
-- statement:
--   The Q3 construction uses the mq gal Sign mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CMTypeGalois/CMTypeFrobenius/MQGalois.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CMTypeGalois/CMTypeFrobenius/MQGalois.lean#L32-L44

import Mathlib
import Definitions.hex_a0.hex_7a.Def_Formalism_CMTypeGalois_StatementField
import Definitions.hex_c7.hex_20.Def_Formalism_CMTypeGalois_CMTypeFrobenius_MQGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open Formalism Formalism.Q3
variable {k : ℕ} {E : Type} [Field E] [NumberField E] {a : Fin k → ℤ} {α : Fin k → E}

theorem Formalism.Q3.mq_galSign_mul (h : IsMQ a α) (ha : ∀ i, a i ≠ 0) (σ τ : Gal(E/ℚ)) :
    galSign α (σ * τ) = galSign α σ * galSign α τ := by sorry
