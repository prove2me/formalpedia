-- Prove2me | Theorems.hex_0e.hex_5b.Thm_CirculantCompanionCore_companion_dim
-- name    : CirculantCompanionCore.companion_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:34:54.317105+00:00
-- url     : https://prove2.me/theorems/0e5be9a9-5918-5039-84b4-3388033057ad
-- title:
--   Companion dim: 1. Companion reduction dimension balance: (n - d) + d = n for d <= n
-- statement:
--   1. Companion reduction dimension balance: (n - d) + d = n for d <= n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.companion_dim` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L28-L31

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.companion_dim (n d : Nat) (h : d ≤ n) :
    (n - d) + d = n := by sorry
