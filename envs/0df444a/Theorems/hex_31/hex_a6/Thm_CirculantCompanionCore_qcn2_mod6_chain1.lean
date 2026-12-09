-- Prove2me | Theorems.hex_31.hex_a6.Thm_CirculantCompanionCore_qcn2_mod6_chain1
-- name    : CirculantCompanionCore.qcn2_mod6_chain1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:36:18.242884+00:00
-- url     : https://prove2.me/theorems/31a69a88-73c0-5687-b3ea-89442b1641bc
-- title:
--   Qcn2 mod6 chain1: 19. 2-adic chain for Q(C_n^2) mult-6 branch step 1: 2^e | 2^(e+2)
-- statement:
--   19. 2-adic chain for Q(C_n^2) mult-6 branch step 1: 2^e | 2^(e+2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.qcn2_mod6_chain1` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L179-L183

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.qcn2_mod6_chain1 (e : Nat) :
    2 ^ e ∣ 2 ^ (e + 2) := by sorry
