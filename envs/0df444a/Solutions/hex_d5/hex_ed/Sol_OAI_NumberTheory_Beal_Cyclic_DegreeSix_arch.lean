-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Cyclic.DegreeSix.arch
-- status  : ACCEPTED   (prove)
-- author  : @Tariolle
-- created : 2026-12-17T08:32:15.147706+00:00
-- url     : https://prove2.me/submissions/70b184c6-daca-4d5b-93ab-4cd351510cab

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- inlined from OAI.NumberTheory.Beal.Cyclic.DegreeSix
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

inductive ShortWeight : ℕ → ℝ → Prop where
  | four : ShortWeight 4 0.22362
  | five : ShortWeight 5 0.25609
  | seven : ShortWeight 7 0.28297
  | eleven : ShortWeight 11 0.29906

inductive LongWeight : ℕ → ℝ → Prop where
  | four : LongWeight 4 0.08986
  | five : LongWeight 5 0.11453
  | seven : LongWeight 7 0.13496
  | eleven : LongWeight 11 0.14718

structure DegreeSix : Prop where
  bound {A J C a b : ℕ} {i j : ℝ} :
    PrimitiveSum A J C → ShortWeight a i → LongWeight b j →
    Full a A → Full b J → Full 3 C →
    i * log A + j * log J ≤ max (logHt A J C / 3) 10 + 2.333

end OAI.NumberTheory.Beal.Cyclic

-- inlined from OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Shape Real

namespace DegreeSix

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

/-! ## Constants -/

/-! ## Active primes -/

variable {s : Bool} {m M : ℝ}

/-! ## Inactive primes -/

/-! ## Local calculations -/

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

/-! ## Archimedean estimate -/

/-! ## Envelope -/

end DegreeSix

open DegreeSix

end OAI.NumberTheory.Beal.Cyclic

section
open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.DegreeSix Real
variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}
variable {s : Bool} {m M : ℝ}
variable {x y : PadicAlgCl p.val} {X Y : ℤ}
theorem solution (h : PrimitiveSum A J C) (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    {x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y) :
    log (‖y+x‖ ^ ((2:ℝ)/hex.n) + ‖y-x‖ ^ ((2:ℝ)/hex.n)) ≤ log 2 + logHt A J C / 3 := by
  have hpx : ‖x‖^2 = A := by rw [← norm_pow, hx, ← hX]; simp
  have hpy : ‖y‖^2 = J := by rw [← norm_pow, hy, ← hY]; simp
  have hprod : ‖y+x‖ * ‖y-x‖ = C := by
    rw [← norm_mul, ← sq_sub_sq, hy, hx, ← Int.cast_sub, hd]
    simp
  have hpos : 0 < ‖y+x‖ :=
    pos_of_mul_pos_left (hprod ▸ (by exact_mod_cast h.c_pos : (0:ℝ) < C)) (norm_nonneg _)
  have hs : (1/2 * ‖y+x‖ + 1/2 * ‖y-x‖) ^ 2 = (max A (max J C) : ℕ) := by
    have he : (A:ℝ) + J + C = 2 * (max A (max J C) : ℕ) := by
      exact_mod_cast (by have := h.eqn; omega : A + J + C = 2 * max A (max J C))
    have hp := parallelogram_law_with_norm ℂ y x
    rw [hpx, hpy] at hp
    linear_combination hp / 4 + hprod / 2 + he / 2
  have hh := (concaveOn_rpow (p := (2:ℝ)/3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (norm_nonneg (y+x))) (Set.mem_Ici.mpr (norm_nonneg (y-x)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (hex.n : ℝ) = 3 by norm_num [n]]
  calc
    _ ≤ log (2 * ((1/2 * ‖y+x‖ + 1/2 * ‖y-x‖) ^ ((2:ℝ)/3))) :=
      log_le_log (by positivity) (by linear_combination 2 * hh)
    _ = _ := by
      rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity), logHt,
        ← hs, log_pow, Nat.cast_ofNat]
      ring

end
