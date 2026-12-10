-- Prove2me | Theorems.hex_25.hex_25.Thm_HypergraphBlowupCore_jensen_square_any_n
-- name    : HypergraphBlowupCore.jensen_square_any_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:13:12.621062+00:00
-- url     : https://prove2.me/theorems/252560af-e083-518e-a143-b093a66879b0
-- title:
--   Jensen square any n: Theorem 2 (Universal Quadratic Jensen Inequality on Fin n):
-- statement:
--   Theorem 2 (Universal Quadratic Jensen Inequality on Fin n):
--       For EVERY n in Nat and EVERY a : Fin n -> Int,
--         (sum_i a_i)^2 <= n * sum_i a_i^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypergraphBlowupCore.jensen_square_any_n` from `lean/HypergraphBlowupCore.lean` (`ARR-2026-5YWR6ZMHE98PQBAM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs", AIRR.SCIENCE record ARR-2026-5YWR6ZMHE98PQBAM, https://airr.science/papers/ARR-2026-5YWR6ZMHE98PQBAM/ (DOI: 10.5281/zenodo.24650475) — lean/HypergraphBlowupCore.lean#L189-L206

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem HypergraphBlowupCore.jensen_square_any_n (n : Nat) (a : Fin n → Int) :
    let S := sumInt n a
    S * S ≤ (n : Int) * sumInt n (fun i => a i * a i) := by sorry
