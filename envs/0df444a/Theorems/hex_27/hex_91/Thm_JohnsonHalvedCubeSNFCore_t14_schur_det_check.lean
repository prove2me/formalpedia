-- Prove2me | Theorems.hex_27.hex_91.Thm_JohnsonHalvedCubeSNFCore_t14_schur_det_check
-- name    : JohnsonHalvedCubeSNFCore.t14_schur_det_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:26:07.366712+00:00
-- url     : https://prove2.me/theorems/27912923-6f90-5680-8f74-c35cd41d5395
-- title:
--   T14 schur det check (ARR-2026-6EMVT3CFN388FBDX)
-- statement:
--   Formalized theorem `JohnsonHalvedCubeSNFCore.t14_schur_det_check` from **Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d** (`ARR-2026-6EMVT3CFN388FBDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/JohnsonHalvedCubeSNFCore.lean` (`ARR-2026-6EMVT3CFN388FBDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d", AIRR.SCIENCE record ARR-2026-6EMVT3CFN388FBDX, https://airr.science/papers/ARR-2026-6EMVT3CFN388FBDX/ â€” src/lean/JohnsonHalvedCubeSNFCore.lean#L43-L44

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem JohnsonHalvedCubeSNFCore.t14_schur_det_check (d : Nat) (hd : d >= 4) :
    2 * (d - 1) - (d - 2) = d := by sorry
