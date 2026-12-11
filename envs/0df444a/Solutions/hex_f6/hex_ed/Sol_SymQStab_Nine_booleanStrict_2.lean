-- Prove2me | solution 2 for SymQStab.Nine.booleanStrict
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:11:52.495676+00:00
-- url     : https://prove2.me/submissions/defc6126-1848-4985-b389-6bf74b872337
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_e0.hex_32.Thm_SymQStab_Nine_compression
import Theorems.hex_ea.hex_3a.Thm_SymQStab_Nine_monotoneStrict
import Theorems.hex_13.hex_0d.Thm_SymQStab_Nine_dictatorValue

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma dictator_of_xor_eq {N : ℕ} {f g : (Fin N → Bool) → ℝ} (m : Fin N → Bool)
    (heq : ∀ x, g x = f (fun y => Bool.xor (x y) (m y))) (hg : IsDictator g) :
    IsDictator f := by
  rcases hg with ⟨i, hi | hi⟩
  · refine ⟨i, ?_⟩
    cases hm : m i
    · left
      intro x
      have h := heq (fun y => Bool.xor (x y) (m y))
      have hx : (fun y => Bool.xor (Bool.xor (x y) (m y)) (m y)) = x := by
        ext y; cases x y <;> cases m y <;> rfl
      rw [hx] at h
      rw [← h, hi]
      simp [hm]
    · right
      intro x
      have h := heq (fun y => Bool.xor (x y) (m y))
      have hx : (fun y => Bool.xor (Bool.xor (x y) (m y)) (m y)) = x := by
        ext y; cases x y <;> cases m y <;> rfl
      rw [hx] at h
      rw [← h, hi]
      cases x i <;> simp [hm]
  · refine ⟨i, ?_⟩
    cases hm : m i
    · right
      intro x
      have h := heq (fun y => Bool.xor (x y) (m y))
      have hx : (fun y => Bool.xor (Bool.xor (x y) (m y)) (m y)) = x := by
        ext y; cases x y <;> cases m y <;> rfl
      rw [hx] at h
      rw [← h, hi]
      simp [hm]
    · left
      intro x
      have h := heq (fun y => Bool.xor (x y) (m y))
      have hx : (fun y => Bool.xor (Bool.xor (x y) (m y)) (m y)) = x := by
        ext y; cases x y <;> cases m y <;> rfl
      rw [hx] at h
      rw [← h, hi]
      cases x i <;> simp [hm]

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  intro N f ρ hbal hbool hndict h0 h1
  obtain ⟨g, hg_bal, hg_bool, hg_mono, hle, heq⟩ :=
    SymQStab.Nine.compression N f ρ hbal hbool h0.le h1.le
  by_cases hg_dict : IsDictator g
  · have hval := SymQStab.Nine.dictatorValue N g ρ hg_dict
    rw [abs_of_pos h0] at hval
    rcases lt_or_eq_of_le hle with hlt | h_eq
    · linarith
    · exfalso
      obtain ⟨m, hm⟩ := heq h0 h1 h_eq
      exact hndict (dictator_of_xor_eq m hm hg_dict)
  · have hstrict := SymQStab.Nine.monotoneStrict N g ρ hg_bal hg_bool hg_mono hg_dict h0 h1
    linarith
