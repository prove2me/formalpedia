-- Prove2me | Theorems.hex_15.hex_d0.Thm_Formalism_GM_leadingTermLemmas_gF_eta_le
-- name    : Formalism.GM.leadingTermLemmas.gF_eta_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:25:04.619181+00:00
-- url     : https://prove2.me/theorems/15d0516d-1481-489c-b07f-0aca7fcf7480
-- title:
--   leading Term Lemmas: g F eta le
-- statement:
--   The leading Term Lemmas construction uses the g F eta le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L1408-L1419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L1408-L1419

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
variable {K : Type} [Field K] {N r : ℕ} (LL : M.Letters (N + 1)) (ρ : Fin r) (e : ℕ)
variable (hv : LL.vec (Fin.last N) = true) (m : Fin (N + 1) × Fin r →₀ ℕ) (hm : M.MultiDeg LL m)
  (hme : e ≤ m (Fin.last N, ρ)) (n : ℕ) (hn : LL.total ≤ n)
include hm hme hn
omit hn

theorem Formalism.GM.leadingTermLemmas.gF_eta_le : ∀ M ∈ (gF (K := K) LL ρ e m).support, M (Fin.last (N + 1), ρ) ≤ LL.total - e := by sorry
