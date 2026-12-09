-- Prove2me | solution 1 for RamanujanPetersson.PicDescent.natCard_frobeniusFixed_PicBar0_eq_prod_one_sub_pow
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:35:47.360465+00:00
-- url     : https://prove2.me/submissions/f3d5303e-8d9f-4c6f-a48e-6ae26055f819

import Mathlib
import Definitions.hex_c4.hex_12.Def_RPLib_F2_038
set_option autoImplicit false

open scoped Polynomial
open RamanujanPetersson.Places RamanujanPetersson.RR RamanujanPetersson.PicDescent

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
    (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
    [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
    [Algebra.IsSeparable (RatFunc Fq) F]
    (Ω : Type) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω] [IsAlgClosed Ω]
    (hk : constField Fq F = ⊥) :
    ∃ ω : Multiset ℂ, Multiset.card ω ≤ 2 * genusF Fq F ∧
      (∀ w ∈ ω, ‖w‖ ≤ Real.sqrt (Fintype.card Fq)) ∧
      (∀ k : ℕ, 1 ≤ k →
        (numPoints Fq F k : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ k - (ω.map (· ^ k)).sum) ∧
      ∀ m : ℕ, 1 ≤ m →
        Finite (fixedBar Ω hk m ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk)) ∧
        (Nat.card (fixedBar Ω hk m ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk)) : ℂ) =
          (ω.map fun w => 1 - w ^ m).prod := by
  obtain ⟨c, h1, h2, h3, h4⟩ := classNumber_bar (Ω := Ω) hk
  refine ⟨c, h1, h2, h3, fun m hm => ?_⟩
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨hf, hcard, hL⟩ := h4 m
  exact ⟨hf, hcard.trans hL⟩
