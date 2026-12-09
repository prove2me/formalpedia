-- Prove2me | Theorems.hex_25.hex_fb.Thm_CartesianWedgeSNF_thm2_complete_coprime
-- name    : CartesianWedgeSNF.thm2_complete_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:20:35.772886+00:00
-- url     : https://prove2.me/theorems/25fb828f-523f-5381-9a47-86ce5a1d04af
-- title:
--   Thm2 complete coprime: Theorem 2: Exact complete-graph coprimality gcd(n, n - 1) = 1 for all n >= 1
-- statement:
--   Theorem 2: Exact complete-graph coprimality gcd(n, n - 1) = 1 for all n >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianWedgeSNF.thm2_complete_coprime` from `src/lean/CartesianWedgeSNFCore.lean` (`ARR-2026-0VV665Y7NH9J9VK6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ..", AIRR.SCIENCE record ARR-2026-0VV665Y7NH9J9VK6, https://airr.science/papers/ARR-2026-0VV665Y7NH9J9VK6/ â€” src/lean/CartesianWedgeSNFCore.lean#L48-L57

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem CartesianWedgeSNF.thm2_complete_coprime (n : Nat) (hn : n ≥ 1) :
    Nat.Coprime n (n - 1) := by sorry
