-- Prove2me | Theorems.hex_1e.hex_58.Thm_BrauerEPRMatching_edmonds_dual_layer_cake_bound
-- name    : BrauerEPRMatching.edmonds_dual_layer_cake_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:48:56.329423+00:00
-- url     : https://prove2.me/theorems/1e58024d-52b0-54e0-9da0-b727fb0e2090
-- title:
--   Edmonds dual layer cake bound: T05: Edmonds dual weight splitting identity: sum of split weights equals W and dual equals nu
-- statement:
--   T05: Edmonds dual weight splitting identity: sum of split weights equals W and dual equals nu.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.edmonds_dual_layer_cake_bound` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L68-L73

theorem BrauerEPRMatching.edmonds_dual_layer_cake_bound (d W_star W_odd y_sum z_odd_sum : Int) :
    (W_star + (d - 1) * y_sum) + (W_odd + (d - 1) * z_odd_sum)
      = (W_star + W_odd) + (d - 1) * (y_sum + z_odd_sum) := by sorry
