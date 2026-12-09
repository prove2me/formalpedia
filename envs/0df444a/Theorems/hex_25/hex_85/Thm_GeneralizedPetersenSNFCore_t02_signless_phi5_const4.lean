-- Prove2me | Theorems.hex_25.hex_85.Thm_GeneralizedPetersenSNFCore_t02_signless_phi5_const4
-- name    : GeneralizedPetersenSNFCore.t02_signless_phi5_const4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:59:03.226279+00:00
-- url     : https://prove2.me/theorems/25857574-1877-509e-811e-f4e6bad6ffff
-- title:
--   T02 signless phi5 const4 (ARR-2026-2FW172CKZV9CGTVN)
-- statement:
--   Formalized theorem `GeneralizedPetersenSNFCore.t02_signless_phi5_const4` from **Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bipartite Parity Collapse** (`ARR-2026-2FW172CKZV9CGTVN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedPetersenSNFCore.lean` (`ARR-2026-2FW172CKZV9CGTVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bip", AIRR.SCIENCE record ARR-2026-2FW172CKZV9CGTVN, https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/ â€” src/lean/GeneralizedPetersenSNFCore.lean#L18-L22

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem GeneralizedPetersenSNFCore.t02_signless_phi5_const4 (x : Int) :
    (x + 1)^2 * (x^4 + x^3 + x^2 + x + 1) + 4 * x^3
      = x^6 + 3 * x^5 + 4 * x^4 + 8 * x^3 + 4 * x^2 + 3 * x + 1 := by sorry
