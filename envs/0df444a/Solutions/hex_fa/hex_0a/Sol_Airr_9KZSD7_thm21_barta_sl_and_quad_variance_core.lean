-- Prove2me | solution 1 for Airr_9KZSD7.thm21_barta_sl_and_quad_variance_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:32:13.385991+00:00
-- url     : https://prove2.me/submissions/b30431a5-1815-49b9-a255-29eafc36ad42

import Definitions.hex_23.hex_f8.Def_Core_9KZSD7

open Airr_9KZSD7

theorem solution :
    Nat.beq (bartaAngNum 3) 4 = true ∧
    Nat.beq (bartaRadNum 3) 6 = true ∧
    Nat.beq (bartaDen 3) 25 = true ∧
    Nat.beq ((1 + 2 - 1) * 1) (bartaAngNum 1) = true ∧
    Nat.beq ((4 + 2 - 1) * 1) (bartaAngNum 4) = true ∧
    Nat.beq ((5 + 2 - 2) * 2) (bartaRadNum 5) = true ∧
    -- Haar (b=0) moments scaled by 24: s2=18, s4=15, E0=E1=6, C4=3, C22=D22=1
    Nat.beq (24 - 18) 6 = true ∧
    Nat.beq (24 + 15 - 2 * 18) 3 = true ∧
    Nat.beq (18 - 15) 3 = true ∧
    -- M_{2,perp}(0) = (C4 - 4 C22 + 2 D22) = (3 - 4 + 2)/24 = 1/24
    Nat.beq (3 + 2 - 4) 1 = true ∧
    -- Sharp V_quad(0) scaled by 48: C22 + |2 C22 - E0 E1| = (2 + (4 - 3))/48 = 3/48 = 1/16
    Nat.beq (2 + (4 - 3)) 3 = true ∧
    Nat.beq (3 * 16) 48 = true ∧
    -- Explicit a = e = (1/sqrt(2), 1/sqrt(2), 0, 0) variance scaled by 192: 3 + 4 + 2 + 3 = 12 = 192/16
    Nat.beq (3 + 4 + 2 + 3) 12 = true ∧
    Nat.beq (12 * 16) 192 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
