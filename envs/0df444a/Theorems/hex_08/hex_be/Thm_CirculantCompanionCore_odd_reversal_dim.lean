-- Prove2me | Theorems.hex_08.hex_be.Thm_CirculantCompanionCore_odd_reversal_dim
-- name    : CirculantCompanionCore.odd_reversal_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:35:05.829871+00:00
-- url     : https://prove2.me/theorems/08be4ee7-2bb9-5428-8b18-1ce91e8ef523
-- title:
--   Odd reversal dim: 2. Odd reversal splitting dimension balance: 1 + m + m = 2*m + 1
-- statement:
--   2. Odd reversal splitting dimension balance: 1 + m + m = 2*m + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.odd_reversal_dim` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L33-L36

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.odd_reversal_dim (m : Nat) :
    1 + m + m = 2 * m + 1 := by sorry
