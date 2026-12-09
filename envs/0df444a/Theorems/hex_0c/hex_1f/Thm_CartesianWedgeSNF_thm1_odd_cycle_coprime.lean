-- Prove2me | Theorems.hex_0c.hex_1f.Thm_CartesianWedgeSNF_thm1_odd_cycle_coprime
-- name    : CartesianWedgeSNF.thm1_odd_cycle_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:21:24.06027+00:00
-- url     : https://prove2.me/theorems/0c1f3868-42c8-5d1f-9822-c7bff25d6184
-- title:
--   Thm1 odd cycle coprime (ARR-2026-0VV665Y7NH9J9VK6)
-- statement:
--   Formalized theorem `CartesianWedgeSNF.thm1_odd_cycle_coprime` from **Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ... [] G_d** (`ARR-2026-0VV665Y7NH9J9VK6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CartesianWedgeSNFCore.lean` (`ARR-2026-0VV665Y7NH9J9VK6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ..", AIRR.SCIENCE record ARR-2026-0VV665Y7NH9J9VK6, https://airr.science/papers/ARR-2026-0VV665Y7NH9J9VK6/ â€” src/lean/CartesianWedgeSNFCore.lean#L30-L46

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem CartesianWedgeSNF.thm1_odd_cycle_coprime (h : Nat) :
    Nat.Coprime (2 * h + 1) (h * (h + 1)) := by sorry
