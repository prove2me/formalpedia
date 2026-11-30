-- Prove2me | Theorems.hex_23.hex_0c.Thm_Formalism_GM_leadingTermLemmas_bihomogeneous_leading_vector
-- name    : Formalism.GM.leadingTermLemmas.bihomogeneous_leading_vector
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:24:47.917825+00:00
-- url     : https://prove2.me/theorems/230cd7c7-6db2-426a-a4c7-dd613788addf
-- title:
--   leading Term Lemmas: bihomogeneous leading vector
-- statement:
--   The leading Term Lemmas construction uses the bihomogeneous leading vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L1369-L1373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L1369-L1373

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

theorem Formalism.GM.leadingTermLemmas.bihomogeneous_leading_vector : BiHom (wW (N := N)) eη (LL.deg (Fin.last N) - e) (n - e) (V0 (K := K) LL ρ e m n) := by sorry
