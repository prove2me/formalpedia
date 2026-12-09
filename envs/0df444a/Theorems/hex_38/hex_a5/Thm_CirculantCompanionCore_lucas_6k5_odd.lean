-- Prove2me | Theorems.hex_38.hex_a5.Thm_CirculantCompanionCore_lucas_6k5_odd
-- name    : CirculantCompanionCore.lucas_6k5_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:37:29.425398+00:00
-- url     : https://prove2.me/theorems/38a5fe57-1bb7-579f-b0de-41a1dd4106fa
-- title:
--   Lucas 6k5 odd: 17. Oddness of L_{6k+5}: L_{6k+5} % 2 = 1
-- statement:
--   17. Oddness of L_{6k+5}: L_{6k+5} % 2 = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.lucas_6k5_odd` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L160-L171

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.lucas_6k5_odd (k : Nat) :
    lucas (6 * k + 5) % 2 = 1 := by sorry
