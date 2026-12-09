-- Prove2me | Theorems.hex_2f.hex_cb.Thm_JohnsonHalvedCubeSNFCore_t12_tri_lap_exponent_check
-- name    : JohnsonHalvedCubeSNFCore.t12_tri_lap_exponent_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:25:52.737606+00:00
-- url     : https://prove2.me/theorems/2fcbdffc-2fb6-5020-bc93-f355e2c1c07e
-- title:
--   T12 tri lap exponent check (ARR-2026-6EMVT3CFN388FBDX)
-- statement:
--   Formalized theorem `JohnsonHalvedCubeSNFCore.t12_tri_lap_exponent_check` from **Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d** (`ARR-2026-6EMVT3CFN388FBDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/JohnsonHalvedCubeSNFCore.lean` (`ARR-2026-6EMVT3CFN388FBDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d", AIRR.SCIENCE record ARR-2026-6EMVT3CFN388FBDX, https://airr.science/papers/ARR-2026-6EMVT3CFN388FBDX/ â€” src/lean/JohnsonHalvedCubeSNFCore.lean#L33-L38

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem JohnsonHalvedCubeSNFCore.t12_tri_lap_exponent_check :
    4 + 1 + 1 + 3 + 1 = 10 ∧
    4 + 2 + 4 + 4 + 1 = 15 ∧
    6 + 1 + 8 + 5 + 1 = 21 ∧
    6 + 2 + 13 + 6 + 1 = 28 ∧
    8 + 1 + 19 + 7 + 1 = 36 := by sorry
