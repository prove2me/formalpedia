-- Prove2me | Theorems.hex_1d.hex_05.Thm_Formalism_Q3_mq_sigma
-- name    : Formalism.Q3.mq_sigma
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:07:09.473575+00:00
-- url     : https://prove2.me/theorems/1d0577eb-28b1-4255-bc96-d929429bdc57
-- title:
--   Q3: mq sigma
-- statement:
--   The Q3 construction uses the mq sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CMTypeGalois/CMTypeFrobenius/MQGalois.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CMTypeGalois/CMTypeFrobenius/MQGalois.lean#L20-L30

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

theorem Formalism.Q3.mq_sigma (h : IsMQ a α) (σ : Gal(E/ℚ)) (i : Fin k) :
    σ (α i) = (((galSign α σ i : ℤˣ) : ℤ) : E) * α i := by sorry
