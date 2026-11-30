-- Prove2me | Theorems.hex_05.hex_81.Thm_Formalism_GM_leadingTermLemmas_sum_update
-- name    : Formalism.GM.leadingTermLemmas.sum_update
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:51:43.250657+00:00
-- url     : https://prove2.me/theorems/05818a88-419c-45be-909b-905e0da90f21
-- title:
--   leading Term Lemmas: sum update
-- statement:
--   The leading Term Lemmas construction uses the sum update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L912-L919
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L912-L919

import Definitions.hex_e3.hex_21.Def_Formalism_MahlerMeasure_HasOrder
import Definitions.hex_de.hex_c1.Def_Formalism_MahlerMeasure_FinalM
import Definitions.hex_73.hex_c5.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamLead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.leadingTermLemmas
open MvPolynomial Finset Formalism.GM
variable {K : Type} [Field K] {N r : ℕ} (LL : M.Letters (N + 1)) (ρ : Fin r)

theorem Formalism.GM.leadingTermLemmas.sum_update {σ' : Type} [Fintype σ'] [DecidableEq σ'] (m : σ' →₀ ℕ) (x0 : σ') (g : σ' → ℕ) :
    ∑ x, m x * g x = ∑ x, (Finsupp.update m x0 0) x * g x + m x0 * g x0 := by sorry
