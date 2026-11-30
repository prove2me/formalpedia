-- Prove2me | solution 1 for Erdos274.CyclotomicBlock.orderOf_le_of_fixedPoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:43.528097+00:00
-- url     : https://prove2.me/submissions/6b3cc0ba-d50c-4402-9bd0-4deca757f815

module
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Field.ZMod
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.CyclotomicBlock
open MulAction
open scoped Pointwise
universe u
namespace Erdos274.CyclotomicBlock
theorem _root_.solution {p q c : ℕ} [hp : Fact p.Prime] (hq : q.Prime)
    (hpq : p ≠ q) {P A : Type*} [Group P] [Group A] [Finite A]
    [MulDistribMulAction P A]
    (hP : IsPGroup p P) (hA : Nat.card A = q ^ c) (hnt : ∃ (x : P) (a : A), x • a ≠ a) :
    orderOf (q : ZMod p) ≤ c := by
  set Fx := FixedPoints.subgroup P A
  obtain ⟨b, hbc, hb⟩ : ∃ b ≤ c, Nat.card Fx = q ^ b :=
    (Nat.dvd_prime_pow hq).mp (hA ▸ Subgroup.card_subgroup_dvd_card Fx)
  have hbne : b ≠ c := by
    rintro rfl
    obtain ⟨x, a, hxa⟩ := hnt
    have htop : Fx = ⊤ := Subgroup.eq_top_of_card_eq Fx (hb.trans hA.symm)
    have hmem : a ∈ Fx := by rw [htop]; exact Subgroup.mem_top a
    exact hxa ((FixedPoints.mem_subgroup P A a).mp hmem x)
  have hmod := hP.card_modEq_card_fixedPoints A
  have hfix : Nat.card (fixedPoints P A) = Nat.card Fx := rfl
  rw [hfix, hb, hA] at hmod
  have hZ : ((q : ZMod p)) ^ c = (q : ZMod p) ^ b := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp h)
  have hone : (q : ZMod p) ^ (c - b) = 1 := by
    have h := hZ
    rw [← Nat.sub_add_cancel hbc, pow_add] at h
    exact (mul_eq_right₀ (pow_ne_zero _ hq0)).mp h
  have hdvd := orderOf_dvd_of_pow_eq_one hone
  have hpos : 0 < c - b := by omega
  exact (Nat.le_of_dvd hpos hdvd).trans (Nat.sub_le c b)
end Erdos274.CyclotomicBlock
