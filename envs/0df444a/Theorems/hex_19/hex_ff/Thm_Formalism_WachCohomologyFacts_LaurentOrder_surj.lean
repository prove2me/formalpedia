-- Prove2me | Theorems.hex_19.hex_ff.Thm_Formalism_WachCohomologyFacts_LaurentOrder_surj
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:20:13.094025+00:00
-- url     : https://prove2.me/theorems/19ff0f4c-7f8d-416f-894d-a7734c9535dc
-- title:
--   Laurent Order: surj
-- statement:
--   The Laurent Order construction uses the surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L517-L594
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L517-L594

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
variable {ℓ : ℕ} (P : PsiData k ℓ) {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
variable (hg : ∀ i j, Ord 1 (g i j - if i = j then 1 else 0))
include hg

theorem Formalism.WachCohomologyFacts.LaurentOrder.surj [CharP k ℓ] (hℓ : 5 ≤ ℓ) {a : ℤ} (ha : ¬ (ℓ : ℤ) ∣ a - 1) {y : Fin n → LaurentSeries k}
    (hy : XS P (a + 1) y) : ∃ x, XS P a x ∧ Gam P g x - x = y := by sorry
