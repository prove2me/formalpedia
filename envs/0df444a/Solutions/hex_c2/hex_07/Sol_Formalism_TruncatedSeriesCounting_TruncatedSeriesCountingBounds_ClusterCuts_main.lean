-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:53:49.737982+00:00
-- url     : https://prove2.me/submissions/126d7813-a95e-4a4b-b65f-eb71ba46db51

import Definitions.hex_7f.hex_b2.Def_Formalism_TruncatedSeriesCounting_PowMemSpanOfMemSpanLinearDistinguished
import Definitions.hex_33.hex_e3.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CutsExist
import Theorems.hex_3a.hex_e2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_fill
import Theorems.hex_86.hex_bc.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_pair
import Theorems.hex_d9.hex_09.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_cluster_chain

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
namespace Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
theorem _root_.solution (n : ℕ) (hj : 1 ≤ j) (hn : j + 1 ≤ n) (hper : ∀ i : ℤ, th (i + n) ↔ th i)
    (hC : ClustersZ j th) : ∃ a : ℤ, Chain j th a (a + n) := by
  by_cases hex : ∃ t : ℤ, th t
  · obtain ⟨t0, ht0⟩ := hex
    obtain ⟨t, ht, htl⟩ : ∃ t : ℤ, th t ∧ ∀ i : ℤ, t < i → i ≤ t + j → ¬ th i := by
      by_cases hl : ∀ i : ℤ, t0 < i → i ≤ t0 + j → ¬ th i
      · exact ⟨t0, ht0, hl⟩
      · push Not at hl
        obtain ⟨g, h1, h2, hg⟩ := hl
        exact ⟨g, hg, (pair hC ht0 hg h1 h2).2⟩
    refine ⟨t, cluster_chain hC hj (t + n) ((hper t).2 ht) ?_ n t (by omega) (by omega) htl⟩
    intro i hi1 hi2 hi
    have : th (i - n) := (hper (i - n)).1 (by rw [sub_add_cancel]; exact hi)
    exact htl (i - n) (by omega) (by omega) this
  · push Not at hex
    refine ⟨0, fill hj n 0 (0 + n) (by omega) (fun i _ _ => hex i) (by omega) (by omega) ?_⟩
    rw [Finset.filter_false_of_mem (fun i _ => hex i)]
    simp
end Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
