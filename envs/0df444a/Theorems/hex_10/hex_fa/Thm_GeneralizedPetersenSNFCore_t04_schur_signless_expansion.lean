-- Prove2me | Theorems.hex_10.hex_fa.Thm_GeneralizedPetersenSNFCore_t04_schur_signless_expansion
-- name    : GeneralizedPetersenSNFCore.t04_schur_signless_expansion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:59:21.838552+00:00
-- url     : https://prove2.me/theorems/10fa271c-4ba5-593f-8d3d-d8dae0c9f02b
-- title:
--   T04 schur signless expansion (ARR-2026-2FW172CKZV9CGTVN)
-- statement:
--   Formalized theorem `GeneralizedPetersenSNFCore.t04_schur_signless_expansion` from **Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bipartite Parity Collapse** (`ARR-2026-2FW172CKZV9CGTVN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedPetersenSNFCore.lean` (`ARR-2026-2FW172CKZV9CGTVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bip", AIRR.SCIENCE record ARR-2026-2FW172CKZV9CGTVN, https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/ â€” src/lean/GeneralizedPetersenSNFCore.lean#L34-L45

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem GeneralizedPetersenSNFCore.t04_schur_signless_expansion (x : Int) :
    (x^2 + 3 * x + 1) * (x^4 + 3 * x^2 + 1) - x^3
      = x^6 + 3 * x^5 + 4 * x^4 + 8 * x^3 + 4 * x^2 + 3 * x + 1 := by sorry
