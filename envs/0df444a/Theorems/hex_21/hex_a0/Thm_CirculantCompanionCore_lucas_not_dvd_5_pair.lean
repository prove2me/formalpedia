-- Prove2me | Theorems.hex_21.hex_a0.Thm_CirculantCompanionCore_lucas_not_dvd_5_pair
-- name    : CirculantCompanionCore.lucas_not_dvd_5_pair
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:36:03.578924+00:00
-- url     : https://prove2.me/theorems/21a09e1b-5268-5a13-8875-48153ee7426e
-- title:
--   Lucas not dvd 5 pair: 10. Universal Lucas non-divisibility by 5: 5 never divides L_n (for all n : Nat)
-- statement:
--   10. Universal Lucas non-divisibility by 5: 5 never divides L_n (for all n : Nat).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.lucas_not_dvd_5_pair` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L79-L96

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.lucas_not_dvd_5_pair (n : Nat) :
    lucas n % 5 ≠ 0 ∧ lucas (n + 1) % 5 ≠ 0 ∧
    ((lucas n % 5 = 2 ∧ lucas (n + 1) % 5 = 1) ∨
     (lucas n % 5 = 1 ∧ lucas (n + 1) % 5 = 3) ∨
     (lucas n % 5 = 3 ∧ lucas (n + 1) % 5 = 4) ∨
     (lucas n % 5 = 4 ∧ lucas (n + 1) % 5 = 2)) := by sorry
