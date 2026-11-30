-- Prove2me | Theorems.hex_42.hex_0e.Thm_Formalism_GM_leadingTermLemmas_multidegree_last_weight_sum
-- name    : Formalism.GM.leadingTermLemmas.multidegree_last_weight_sum
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:51:01.862747+00:00
-- url     : https://prove2.me/theorems/420e7e07-ec9b-4b86-9486-7f1426c90a6b
-- title:
--   leading Term Lemmas: multidegree last weight sum
-- statement:
--   The leading Term Lemmas construction uses the multidegree last weight sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L932-L938
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L932-L938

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

theorem Formalism.GM.leadingTermLemmas.multidegree_last_weight_sum (m : Fin (N + 1) × Fin r →₀ ℕ) (hm : M.MultiDeg LL m) :
    ∑ x, m x * (if x.1 = Fin.last N then 1 else 0) = LL.deg (Fin.last N) := by sorry
