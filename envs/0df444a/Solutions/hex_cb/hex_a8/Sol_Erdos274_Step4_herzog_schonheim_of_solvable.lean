-- Prove2me | solution 1 for Erdos274.Step4.herzog_schonheim_of_solvable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:34:46.782071+00:00
-- url     : https://prove2.me/submissions/86285f8b-c8fe-4e02-9ef6-0fb19844c929

module
public import Definitions.hex_d1.hex_bc.Def_Erdos274_KnownCases_Solvable_SevenCB
public import Definitions.hex_f6.hex_19.Def_Erdos274_KnownCases_Solvable_Step4Structure
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Definitions.hex_25.hex_fb.Def_Erdos274_KnownCases_Solvable_SmallPrimes
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
public import Definitions.hex_ab.hex_73.Def_Erdos274_KnownCases_Solvable_Step4
public import Theorems.hex_36.hex_cf.Thm_Erdos274_Step4_false_of_minimal

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4
open QuotientShadow SevenJoin ExpWeight ApexCharging DivisorWeight SevenClosure PrimeOrder
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] {κ : Type v} [Fintype κ]
namespace Erdos274.Step4
theorem _root_.solution (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] : GroupSatisfiesHerzogSchonheim.{u, v} G := by
  suffices h : ∀ N : ℕ, ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = N → GroupSatisfiesHerzogSchonheim.{u, v} G from h _ G rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G _ _ _ hG ι _ P hι
    by_contra hno
    push Not at hno
    have hinj : Function.Injective fun i ↦ (P.parts i).index := fun i j h ↦ by
      by_contra hij
      exact hno i j hij h
    have hmin : AllFiniteSolvableGroupsBelowSatisfyHerzogSchonheim.{u, v} (Nat.card G) :=
      fun Q _ _ _ hQ ↦ ih (Nat.card Q) (hG ▸ hQ) Q rfl
    exact false_of_minimal P hι hinj hmin
end Erdos274.Step4
