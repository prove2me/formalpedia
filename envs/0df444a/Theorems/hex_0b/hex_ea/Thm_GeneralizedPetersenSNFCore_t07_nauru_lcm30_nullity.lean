-- Prove2me | Theorems.hex_0b.hex_ea.Thm_GeneralizedPetersenSNFCore_t07_nauru_lcm30_nullity
-- name    : GeneralizedPetersenSNFCore.t07_nauru_lcm30_nullity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:59:53.325965+00:00
-- url     : https://prove2.me/theorems/0beaac7a-7aa2-5f37-9c2e-44d7fb6839a0
-- title:
--   T07 nauru lcm30 nullity (ARR-2026-2FW172CKZV9CGTVN)
-- statement:
--   Formalized theorem `GeneralizedPetersenSNFCore.t07_nauru_lcm30_nullity` from **Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bipartite Parity Collapse** (`ARR-2026-2FW172CKZV9CGTVN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedPetersenSNFCore.lean` (`ARR-2026-2FW172CKZV9CGTVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bip", AIRR.SCIENCE record ARR-2026-2FW172CKZV9CGTVN, https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/ â€” src/lean/GeneralizedPetersenSNFCore.lean#L55-L57

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem GeneralizedPetersenSNFCore.t07_nauru_lcm30_nullity :
    nullityGP2A 30 = 6 ∧ gp2RankA 30 = 54 := by sorry
