-- Prove2me | Theorems.hex_29.hex_7a.Thm_AbelianRamsey_mirror_nonOneBalanced
-- name    : AbelianRamsey.mirror_nonOneBalanced
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:18:39.939016+00:00
-- url     : https://prove2.me/theorems/297a9e1e-db8e-5289-bff5-5753385b5876
-- title:
--   Mirror non One Balanced: **Theorem 4.2 (Part 1 — Strictly Non-1-Balanced):**
-- statement:
--   **Theorem 4.2 (Part 1 — Strictly Non-1-Balanced):**
--       At block length `h`, `mirrorS h p` attains weights `p - 1` (at `i = 0`) and `p + 1` (at `i = h`),
--       giving balance defect `2` for every `h ≥ 2` and `1 ≤ p < h`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.mirror_nonOneBalanced` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L766-L784

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.mirror_nonOneBalanced (h p : Nat) (hh : 2 ≤ h) (hp1 : 1 ≤ p) :
    blockWt (mirrorS h p) 0 h = p - 1 ∧ blockWt (mirrorS h p) h h = p + 1 := by sorry
