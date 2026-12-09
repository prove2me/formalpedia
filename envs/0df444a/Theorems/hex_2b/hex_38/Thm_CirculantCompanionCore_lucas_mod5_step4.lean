-- Prove2me | Theorems.hex_2b.hex_38.Thm_CirculantCompanionCore_lucas_mod5_step4
-- name    : CirculantCompanionCore.lucas_mod5_step4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:36:42.650954+00:00
-- url     : https://prove2.me/theorems/2b381564-b87a-534b-8000-463eb52c8a71
-- title:
--   Lucas mod5 step4: 9. Lucas 4-step modular congruence mod 5: L_{n+4} % 5 = (3*L_{n+1} + 2*L_n) % 5
-- statement:
--   9. Lucas 4-step modular congruence mod 5: L_{n+4} % 5 = (3*L_{n+1} + 2*L_n) % 5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.lucas_mod5_step4` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L74-L77

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.lucas_mod5_step4 (n : Nat) :
    lucas (n + 4) % 5 = (3 * lucas (n + 1) + 2 * lucas n) % 5 := by sorry
