-- Prove2me | Theorems.hex_11.hex_fa.Thm_CirculantCompanionCore_lplus_det_id
-- name    : CirculantCompanionCore.lplus_det_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:36:36.698605+00:00
-- url     : https://prove2.me/theorems/11fa4490-216b-5363-921b-50e3086f3a63
-- title:
--   Lplus det id: 22. Exact gcd-quotient cancellation: gcd(n, F) * (n / gcd(n, F)) = n
-- statement:
--   22. Exact gcd-quotient cancellation: gcd(n, F) * (n / gcd(n, F)) = n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.lplus_det_id` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L201-L204

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.lplus_det_id (n F : Nat) :
    Nat.gcd n F * (n / Nat.gcd n F) = n := by sorry
