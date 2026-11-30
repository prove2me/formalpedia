-- Prove2me | solution 1 for BooleanIsoperimetry.H_add_le_H_add_of_ge_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:41:56.556466+00:00
-- url     : https://prove2.me/submissions/e30a8027-1c3b-49c8-b506-b089e3d33d24

module
public import Definitions.hex_7f.hex_2f.Def_LeanPool_BooleanIsoperimetry_Cascade
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Definitions.hex_36.hex_90.Def_LeanPool_BooleanIsoperimetry_Macaulay
public import Theorems.hex_a2.hex_f1.Thm_BooleanIsoperimetry_mem_neighborhood_iff
attribute [local simp] BooleanIsoperimetry.mem_neighborhood_iff



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open BooleanIsoperimetry
namespace BooleanIsoperimetry
theorem _root_.solution (n a b c d : ℕ) (hab : a + b = c + d) (hca : c ≤ a)
    (hinc : ∀ i < a - c, H (n + 1) (c + i) + H (n + 1) (d - i) ≤
      H (n + 1) (c + i + 1) + H (n + 1) (d - i - 1)) :
    H (n + 1) c + H (n + 1) d ≤ H (n + 1) a + H (n + 1) b := by
  generalize hd : a - c = delta
  have ha : a = c + delta := by omega
  have hd2 : b = d - delta := by omega
  subst ha hd2
  clear hab hca hd
  induction delta with
  | zero =>
    simp
  | succ delta ih =>
    have h1 : H (n + 1) (c + delta) + H (n + 1) (d - delta) ≤
        H (n + 1) (c + (delta + 1)) + H (n + 1) (d - (delta + 1)) := by
      have hinc_d := hinc delta (by omega)
      have hrw1 : c + (delta + 1) = c + delta + 1 := by omega
      have hrw2 : d - (delta + 1) = d - delta - 1 := by omega
      rw [hrw1, hrw2]
      exact hinc_d
    have h2 : H (n + 1) c + H (n + 1) d ≤ H (n + 1) (c + delta) + H (n + 1) (d - delta) :=
      ih (fun i hi => hinc i (by omega))
    omega
end BooleanIsoperimetry
