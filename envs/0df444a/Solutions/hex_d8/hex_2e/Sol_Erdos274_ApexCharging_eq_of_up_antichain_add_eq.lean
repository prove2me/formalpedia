-- Prove2me | solution 1 for Erdos274.ApexCharging.eq_of_up_antichain_add_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:07:02.418729+00:00
-- url     : https://prove2.me/submissions/a021d3d3-9562-43a5-90a5-a931ce2bfc28

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
omit [DecidableEq ι]
namespace Erdos274.ApexCharging
theorem _root_.solution {H₀ : Set (ι → ℕ)}
    (hH₀ : IsAntichain (· ≤ ·) H₀) {h hd l e : ι → ℕ}
    (hh : h ∈ H₀) (hhd : hd ∈ up H₀) (hle : e ≤ l) (hpt : hd + l = h + e) :
    hd = h ∧ l = e := by
  have hle' : hd ≤ h := fun m ↦ by
    apply Nat.le_of_add_le_add_right
    calc
      hd m + e m ≤ hd m + l m := Nat.add_le_add_left (hle m) _
      _ = h m + e m := congrFun hpt m
  obtain ⟨g, hg, hgd⟩ := hhd
  have hgh : g = h := by
    by_contra hne
    exact hH₀ hg hh hne (hgd.trans hle')
  subst hgh
  have hdh : hd = g := le_antisymm hle' hgd
  subst hdh
  exact ⟨rfl, add_left_cancel hpt⟩
end Erdos274.ApexCharging
