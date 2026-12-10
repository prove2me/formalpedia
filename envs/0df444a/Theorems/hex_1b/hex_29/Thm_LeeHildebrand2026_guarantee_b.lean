-- Prove2me | Theorems.hex_1b.hex_29.Thm_LeeHildebrand2026_guarantee_b
-- name    : LeeHildebrand2026.guarantee_b
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:24:25.657366+00:00
-- url     : https://prove2.me/theorems/1b29be70-e744-5200-8ac7-be092a58dc2b
-- title:
--   Guarantee (b): Phi(S) is contained in Phi_S
-- statement:
--   A Nash equilibrium of the original game whose supports lie in the sample is an equilibrium of the sampled game.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3, Proposition prop:guarantee (b)

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem guarantee_b {m n : ℕ} (A B : Fin m → Fin n → ℝ) (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n)) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (h : IsNash A B x y) (hx : SupportedOn x S₁) (hy : SupportedOn y S₂) :
    IsSampledNash A B S₁ S₂ x y := by sorry

end LeeHildebrand2026
