-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.no_properCounterexampleSubpartition_of_solvable_minimality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:32.736897+00:00
-- url     : https://prove2.me/submissions/0f388fb8-8229-4147-9e98-23aa3b704c1b

module
public import Definitions.hex_b3.hex_39.Def_Erdos274_Statements
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
universe u v
open Erdos274.Group Erdos274.Group.ExactCovering
variable {G : Type u} [Group G] [Finite G]
variable {ι : Type v} [Fintype ι]
variable [Group.IsSolvable G]
namespace Erdos274.Group.ExactCovering
theorem _root_.solution
    (P : Group.ExactCovering G ι)
    (hinjective : Function.Injective fun i ↦ (P.parts i).index)
    (hminimal :
      AllFiniteSolvableGroupsBelowSatisfyHerzogSchonheim.{u, v} (Nat.card G)) :
    ¬ P.HasProperCounterexampleSubpartition := by
  intro hsub
  rcases hsub with ⟨K, κ, instκ, Q, e, hK, hκ, hfactor⟩
  let : Fintype κ := instκ
  have hKcard : Nat.card K < Nat.card G := by
    have hmul := Subgroup.card_mul_index K
    have hposK : 0 < Nat.card K := Nat.card_pos
    have hposG : 0 < Nat.card G := Nat.card_pos
    have hne1 : K.index ≠ 1 := mt Subgroup.index_eq_one.mp hK.ne
    have hgt1 : 1 < K.index := by
      rcases Nat.eq_zero_or_pos K.index with h0 | hpos
      · rw [h0, mul_zero] at hmul; omega
      · omega
    exact (lt_mul_of_one_lt_right hposK hgt1).trans_eq hmul
  have hHS : GroupSatisfiesHerzogSchonheim.{u, v} K :=
    hminimal K hKcard
  obtain ⟨a, b, hab, hlocal⟩ := hHS κ Q hκ
  have hglobal :
      (P.parts (e a)).index = (P.parts (e b)).index := by
    rw [hfactor a, hfactor b, hlocal]
  have heq : e a = e b := hinjective hglobal
  exact hab (e.injective heq)
end Erdos274.Group.ExactCovering
