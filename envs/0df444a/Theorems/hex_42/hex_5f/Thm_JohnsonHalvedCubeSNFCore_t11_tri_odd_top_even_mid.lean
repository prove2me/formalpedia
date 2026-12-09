-- Prove2me | Theorems.hex_42.hex_5f.Thm_JohnsonHalvedCubeSNFCore_t11_tri_odd_top_even_mid
-- name    : JohnsonHalvedCubeSNFCore.t11_tri_odd_top_even_mid
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:25:44.730309+00:00
-- url     : https://prove2.me/theorems/425fa676-da86-5f8d-8271-c350ff8b530b
-- title:
--   T11 tri odd top even mid (ARR-2026-6EMVT3CFN388FBDX)
-- statement:
--   Formalized theorem `JohnsonHalvedCubeSNFCore.t11_tri_odd_top_even_mid` from **Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d** (`ARR-2026-6EMVT3CFN388FBDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/JohnsonHalvedCubeSNFCore.lean` (`ARR-2026-6EMVT3CFN388FBDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d", AIRR.SCIENCE record ARR-2026-6EMVT3CFN388FBDX, https://airr.science/papers/ARR-2026-6EMVT3CFN388FBDX/ â€” src/lean/JohnsonHalvedCubeSNFCore.lean#L30-L31

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem JohnsonHalvedCubeSNFCore.t11_tri_odd_top_even_mid (n : Nat) (hn : n >= 5) :
    n - 1 + 1 = n ∧ n - 2 + 2 = n := by sorry
