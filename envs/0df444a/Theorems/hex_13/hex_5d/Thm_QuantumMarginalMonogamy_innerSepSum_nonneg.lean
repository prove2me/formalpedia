-- Prove2me | Theorems.hex_13.hex_5d.Thm_QuantumMarginalMonogamy_innerSepSum_nonneg
-- name    : QuantumMarginalMonogamy.innerSepSum_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:03:22.136409+00:00
-- url     : https://prove2.me/theorems/135db270-62b6-5da4-aaab-958b82dbb73c
-- title:
--   Inner Sep Sum nonneg (ARR-2026-4NKM0KEQFD8NZR4H)
-- statement:
--   Formalized theorem `QuantumMarginalMonogamy.innerSepSum_nonneg` from **Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry** (`ARR-2026-4NKM0KEQFD8NZR4H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L620-L640

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.innerSepSum_nonneg
    (pk : Int) (k : Nat) (overlapB asymAC : Nat → Nat → Int) (xs : List (Int × Nat))
    (hpk : 0 ≤ pk)
    (hxs : ∀ e ∈ xs, 0 ≤ e.1)
    (hB : ∀ i j, 0 ≤ overlapB i j)
    (hAC : ∀ i j, 0 ≤ asymAC i j) :
    0 ≤ innerSepSum pk k overlapB asymAC xs := by sorry
