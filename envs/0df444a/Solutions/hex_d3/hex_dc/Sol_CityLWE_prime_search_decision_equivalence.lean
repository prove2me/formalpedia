-- Prove2me | solution 1 for CityLWE.prime_search_decision_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T21:18:46.749539+00:00
-- url     : https://prove2.me/submissions/1e030363-4ed2-41e1-95b0-1c559fbf7875

import Definitions.hex_aa.hex_3e.Def_CityLWE_DecisionExperiment
import Theorems.hex_e1.hex_87.Thm_CityLWE_searchHard_implies_decisionHard
import Theorems.hex_99.hex_84.Thm_CityLWE_decisionHard_implies_searchHard
open QAlgorithms.Complexity PPSLattice CityLWE

theorem solution (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (χ : (n : ℕ) → PMF (ZMod (q n))) :
    SearchHard id q χ ↔ DecisionHard id q χ :=
  ⟨searchHard_implies_decisionHard q hq_time hq_prime hq_poly χ,
   decisionHard_implies_searchHard q hq_time hq_prime hq_poly χ⟩
