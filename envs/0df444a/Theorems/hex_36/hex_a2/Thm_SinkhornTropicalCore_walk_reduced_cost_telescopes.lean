-- Prove2me | Theorems.hex_36.hex_a2.Thm_SinkhornTropicalCore_walk_reduced_cost_telescopes
-- name    : SinkhornTropicalCore.walk_reduced_cost_telescopes
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:04:44.845211+00:00
-- url     : https://prove2.me/theorems/36a2f50e-f5eb-5171-b7d8-51dcb417b3be
-- title:
--   Walk reduced cost telescopes (ARR-2026-15YWB6H0GB91CR4Z)
-- statement:
--   Formalized theorem `SinkhornTropicalCore.walk_reduced_cost_telescopes` from **Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport** (`ARR-2026-15YWB6H0GB91CR4Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L134-L151

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.walk_reduced_cost_telescopes {n : Nat} (C : Fin n → Fin n → Int)
    (f : Fin n → Int) :
    ∀ (u : Fin n) (rest : List (Fin n)),
      walkCost (fun a b => reducedCost C f a b) (u :: rest) =
      walkCost C (u :: rest) - f u + f ((u :: rest).getLast (by simp)) := by sorry
