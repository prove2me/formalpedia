-- Prove2me | Theorems.hex_18.hex_df.Thm_AbelianRamsey_Ur_delta_caseA_nonconst
-- name    : AbelianRamsey.Ur_delta_caseA_nonconst
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:19:37.246887+00:00
-- url     : https://prove2.me/theorems/18dff588-2b68-5215-a4d2-c29a3c156bc2
-- title:
--   Ur delta case A nonconst: **Theorem 6.3 (Case A: `Delta = 0` Non-Constancy on Every Residue Class mod `r - 1`):**
-- statement:
--   **Theorem 6.3 (Case A: `Delta = 0` Non-Constancy on Every Residue Class mod `r - 1`):**
--       For every `r ≥ 4` and every `c ∈ {0, ..., r - 2}`, `delta(c) ≠ delta(t')` for an explicit
--       `t' ≡ c (mod r - 1)` in `[0, P)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.Ur_delta_caseA_nonconst` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L1157-L1224

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.Ur_delta_caseA_nonconst (r c : Nat) (hr : 4 ≤ r) (hc : c ≤ r - 2) :
    let P := (r - 1) * (r + 1)
    let t' := if c = 0 then r - 1 else c * r + (r - 1)
    t' < P ∧ t' % (r - 1) = c ∧
    (r - 1) * UrS r c + t' ≠ (r - 1) * UrS r t' + c := by sorry
