-- Prove2me | solution 1 for RhoMin.rhoMin_log_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T13:48:43.671174+00:00
-- url     : https://prove2.me/submissions/759d5ba6-551c-4932-91ce-9e59ca81fbc6

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Theorems.hex_db.hex_f1.Thm_RhoMin_lower_bound
import Theorems.hex_2d.hex_c3.Thm_RhoMin_upper_bound14
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Log
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace RhoMin

variable {n : ℕ}

theorem rhoMin_le (σ : Equiv.Perm (Fin n)) : rhoMin n ≤ rho σ :=
  Finset.inf'_le _ (Finset.mem_univ σ)

theorem exists_rhoMin (n : ℕ) : ∃ σ : Equiv.Perm (Fin n), rho σ = rhoMin n := by
  obtain ⟨σ, -, h⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Equiv.Perm (Fin n))) rho
  exact ⟨σ, h.symm⟩
end RhoMin

namespace RhoMin

theorem upper_bound {n : ℕ} (hn : 2 ≤ n) : ∃ σ : Equiv.Perm (Fin n), 2 ^ rho σ ≤ n ^ 16 := by
  obtain ⟨σ, hσ⟩ := upper_bound14 hn
  exact ⟨σ, hσ.trans (Nat.pow_le_pow_right (by omega) (by decide))⟩

/-- Both bounds on ρ_min(n). -/
theorem rhoMin_bounds {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ 2 ^ rhoMin n ∧ 2 ^ rhoMin n ≤ n ^ 16 := by
  obtain ⟨σ, hσ⟩ := exists_rhoMin n
  obtain ⟨τ, hτ⟩ := upper_bound hn
  refine ⟨hσ ▸ lower_bound (by omega) σ, ?_⟩
  exact le_trans (Nat.pow_le_pow_right (by decide : 2 > 0) (rhoMin_le τ)) hτ

/-- The lower bound in the form ⌈log₂(n + 1)⌉ ≤ ρ_min(n). -/
theorem clog_le_rhoMin {n : ℕ} (hn : 2 ≤ n) : Nat.clog 2 (n + 1) ≤ rhoMin n :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (rhoMin_bounds hn).1
end RhoMin

open RhoMin

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 (n + 1) ≤ rhoMin n ∧ (rhoMin n : ℝ) ≤ 14 * Real.logb 2 n := by
  refine ⟨clog_le_rhoMin hn, ?_⟩
  obtain ⟨σ, hσ⟩ := upper_bound14 hn
  have h1 : 2 ^ rhoMin n ≤ n ^ 14 :=
    le_trans (Nat.pow_le_pow_right (by decide) (rhoMin_le σ)) hσ
  have h2 : (2 : ℝ) ^ rhoMin n ≤ (n : ℝ) ^ 14 := by exact_mod_cast h1
  have h3 : (rhoMin n : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ 14) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact h2
  rw [Real.logb_pow] at h3
  simpa using h3
