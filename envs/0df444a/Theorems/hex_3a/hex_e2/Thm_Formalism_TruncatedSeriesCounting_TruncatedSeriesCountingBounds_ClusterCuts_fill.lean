-- Prove2me | Theorems.hex_3a.hex_e2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_fill
-- name    : Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.fill
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:31:35.43128+00:00
-- url     : https://prove2.me/theorems/3ae2b03a-14eb-5f24-891d-755d3abc5027
-- title:
--   Cluster Cuts: fill
-- statement:
--   The Cluster Cuts construction uses the fill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CutsExist.lean#L56-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CutsExist.lean#L56-L98

import Definitions.hex_7f.hex_b2.Def_Formalism_TruncatedSeriesCounting_PowMemSpanOfMemSpanLinearDistinguished
import Definitions.hex_33.hex_e3.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CutsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds
open Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
variable (j : ℕ) (th : ℤ → Prop) [DecidablePred th]
variable {j th}

theorem Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.fill (hj : 1 ≤ j) (s : ℕ) : ∀ (a e : ℤ), j ≤ s →
    (∀ i : ℤ, a < i → i ≤ a + s → ¬ th i) → a + s ≤ e → e ≤ a + s + j + 1 →
    ((Finset.Ioc (a + s) e).filter th).card ≤ 2 → Chain j th a e := by sorry
