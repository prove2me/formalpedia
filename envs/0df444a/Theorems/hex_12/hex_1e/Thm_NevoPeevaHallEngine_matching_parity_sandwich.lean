-- Prove2me | Theorems.hex_12.hex_1e.Thm_NevoPeevaHallEngine_matching_parity_sandwich
-- name    : NevoPeevaHallEngine.matching_parity_sandwich
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:51:45.477364+00:00
-- url     : https://prove2.me/theorems/121e398e-ce8e-5a76-9a0e-eebd8a6c4bf0
-- title:
--   Matching parity sandwich: Theorem 2.6b (Exact Parity Sandwich of Lemma 12):
-- statement:
--   Theorem 2.6b (Exact Parity Sandwich of Lemma 12):
--       If `δ = n - 2ν` satisfies `-μ ≤ δ ≤ -μ + 1`, then `ν = (n + μ) / 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NevoPeevaHallEngine.matching_parity_sandwich` from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L789-L795

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.matching_parity_sandwich (n ν : Nat) (μ : Int)
    (hlo : -μ ≤ (n : Int) - 2 * (ν : Int))
    (hhi : (n : Int) - 2 * (ν : Int) ≤ -μ + 1) :
    (ν : Int) = ((n : Int) + μ) / 2 := by sorry
