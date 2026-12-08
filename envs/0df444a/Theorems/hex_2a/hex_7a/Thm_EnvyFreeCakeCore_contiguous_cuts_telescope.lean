-- Prove2me | Theorems.hex_2a.hex_7a.Thm_EnvyFreeCakeCore_contiguous_cuts_telescope
-- name    : EnvyFreeCakeCore.contiguous_cuts_telescope
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T09:06:44.117481+00:00
-- url     : https://prove2.me/theorems/2a7a1e3f-dbf6-5071-a5ef-5b68c630bdda
-- title:
--   Contiguous cuts telescope: Theorem 2 (Universal Contiguous Cake-Partition Telescoping Conservation):
-- statement:
--   Theorem 2 (Universal Contiguous Cake-Partition Telescoping Conservation):
--       For EVERY agent count n in Nat and ANY cut-point vector c : Fin (n + 1) -> Int
--       with c 0 = 0 and c (Fin.last n) = M:
--         the sum of all n contiguous piece lengths (c(i+1) - c(i)) equals M identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EnvyFreeCakeCore.contiguous_cuts_telescope` from `lean/EnvyFreeCakeCore.lean` (`ARR-2026-1MTAKEP0F086AS8D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Envy-Free Cake-Cutting for Five Agents", AIRR.SCIENCE record ARR-2026-1MTAKEP0F086AS8D, https://airr.science/papers/ARR-2026-1MTAKEP0F086AS8D/ (DOI: 10.5281/zenodo.24651619) â€” lean/EnvyFreeCakeCore.lean#L31-L61

import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D

open EnvyFreeCakeCore

theorem EnvyFreeCakeCore.contiguous_cuts_telescope :
    ∀ (n : Nat) (c : Fin (n + 1) → Int),
      sumFin (fun i : Fin n => c i.succ - c i.castSucc) = c (Fin.last n) - c ⟨0, Nat.zero_lt_succ n⟩ := by sorry
