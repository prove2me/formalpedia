-- Prove2me | solution 1 for LX.AffineScan.scan_deadline_of_prefix_bound
-- status  : ACCEPTED   (prove)
-- author  : @chaos-ghost
-- created : 2026-11-02T20:30:36.302056+00:00
-- url     : https://prove2.me/submissions/cbf273ab-33b6-4a80-a292-55346bb4def9

/-
Adapted from https://github.com/snow-ghost/glushkov-lx-lean at 8cddcd222b591673dc63475d9d45b9ed5c6eb92c.
MIT License

Copyright (c) 2026 S. Uskov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
import Mathlib
import Definitions.hex_49.hex_5d.Def_LX_AffineCrossings
import Definitions.hex_af.hex_a9.Def_LX_AffineScan
import Definitions.hex_af.hex_12.Def_LX_BackwardDepth
import Definitions.hex_d4.hex_dd.Def_LX_DeadlinePrice
import Definitions.hex_49.hex_7e.Def_LX_DepthReturn
import Definitions.hex_ef.hex_95.Def_LX_FiniteDescentRank
import Definitions.hex_aa.hex_b9.Def_LX_FiniteInversionBalance
import Definitions.hex_7f.hex_1a.Def_LX_FiniteWindow
import Definitions.hex_8f.hex_60.Def_LX_FirstLapFormula
import Definitions.hex_22.hex_3f.Def_LX_Graph
import Definitions.hex_13.hex_b3.Def_LX_PhysicalModel
import Definitions.hex_3e.hex_b0.Def_LX_SweepCarrier
import Definitions.hex_ed.hex_38.Def_LX_SymmetricWordMetric
import Definitions.hex_0f.hex_d9.Def_LX_WordMetric
import Theorems.hex_e7.hex_c3.Thm_LX_AffineScan_first_lap_depth_formula
import Theorems.hex_dc.hex_25.Thm_LX_AffineScan_prefix_minimum_le_iff

namespace Int
end Int
namespace LX
end LX
namespace LX.AffineScan
end LX.AffineScan
namespace LX.AnchoredPhases
end LX.AnchoredPhases
namespace LX.Core
end LX.Core
namespace LX.Core.AffineLift
end LX.Core.AffineLift
namespace LX.Core.BufferProgram
end LX.Core.BufferProgram
namespace LX.Core.FiniteCoordinates
end LX.Core.FiniteCoordinates
namespace LX.Core.FiniteCuts
end LX.Core.FiniteCuts
namespace LX.Core.FiniteGaps
end LX.Core.FiniteGaps
namespace LX.Core.FiniteWindow
end LX.Core.FiniteWindow
namespace LX.Core.LiftedModel
end LX.Core.LiftedModel
namespace LX.Core.PeriodicBuffer
end LX.Core.PeriodicBuffer
namespace LX.Core.PhysicalModel
end LX.Core.PhysicalModel
namespace LX.Core.PrunedLift
end LX.Core.PrunedLift
namespace LX.Core.RotationWords
end LX.Core.RotationWords
namespace LX.Core.ZeroGap
end LX.Core.ZeroGap
namespace LX.ForwardCarrier
end LX.ForwardCarrier
namespace List
end List

section
/-! Compatibility aliases for core if-then-else lemmas renamed after Lean 4.33.1.
The source proof bodies use the newer names; these aliases preserve their types.
-/
namespace LX
universe u

theorem ite_eq_left {α : Sort u} {p : Prop} {inst : Decidable p} {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort u} {p : Prop} {inst : Decidable p} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := if_neg h

end LX

namespace List
universe u

end List

/-
The following proof is adapted from Mathlib, copyright (c) 2026 Seewoo Lee,
licensed under Apache 2.0. Source revision 56a005855ea17e0b0958f73ec801ae140b0a1679,
Mathlib/Algebra/Order/Floor/BigOperators.lean, lines 28-45.
-/
namespace Int
open scoped BigOperators


end Int

end

section
/-!
The L/R/X Cayley graph on `Equiv.Perm (Fin n)`. Right multiplication acts
on positions: `L` rotates the list to the left, `R` to the right, and `X`
exchanges its first two entries. The extended diameter avoids the convention
that a disconnected graph has natural-valued diameter zero.
-/
namespace LX.Core



















@[simp] theorem eval_nil {n : ℕ} [NeZero n] : eval (n := n) [] = 1 := rfl

@[simp] theorem eval_cons {n : ℕ} [NeZero n] (a : Letter) (w : List Letter) :
    eval (n := n) (a :: w) = a.eval * eval w := by simp [eval]

@[simp] theorem eval_append {n : ℕ} [NeZero n] (u v : List Letter) :
    eval (n := n) (u ++ v) = eval u * eval v := by simp [eval]






end LX.Core

end

section
/-! Signed affine crossing data obtained from an actual balanced phase lift.
The row-sum identity is proved from bijectivity of endpoint residues. -/
namespace LX.Core.AffineLift
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]






















@[simp] theorem crossing_self (d : Fin n → ℤ) (i : Fin n) : crossing d i i = 0 := by
  simp [crossing, crossingNumerator]









end LX.Core.AffineLift

end

section
/-! Physical positions, a paid cursor, and literal L/R/X words.
Every physical operation is proved to induce the same visible generator.
A realized balanced lift ends at the original target in its exact orientation. -/
namespace LX.Core.PhysicalModel
open scoped Fin.IntCast Fin.NatCast Fin.CommRing
open AffineLift



variable {n : ℕ} [NeZero n]















@[simp] theorem visible_initial : visible (initial (n := n)) = 1 := by
  simp [visible, initial]


end LX.Core.PhysicalModel

end

section
/-! Extend a finite permutation to a contiguous window of a larger ambient
permutation, fixing every external label. No ambient size is changed. -/
namespace LX.Core.FiniteWindow
variable {n b : ℕ}



















@[simp] theorem permutation_embed (W : Window n b) (p : State b) (i : Fin b) :
    permutation W p (embed W i)=embed W (p i) := p.extendDomain_apply_image (windowEquiv W) i



@[simp] theorem permutation_symm (W : Window n b) (p : State b) :
    (permutation W p).symm=permutation W p.symm := rfl







end LX.Core.FiniteWindow

end

section
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ}



@[simp] theorem mem_descendingPositions (p : State n) (i : Fin n) :
    i ∈ descendingPositions p ↔ (p i).val < i.val := by
  simp [descendingPositions]









@[simp] theorem descending_positions_one : descendingPositions (1 : State n) = ∅ := by
  ext i
  simp




















end LX.Core.FiniteCuts

end

section
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ}



@[simp] theorem inversion_indicator_self (p : State n) (i : Fin n) :
    inversionIndicator p i i=0 := by simp [inversionIndicator]















end LX.Core.FiniteCuts

end

section
namespace LX.Core



@[simp] theorem Letter.eval_inverse {n : ℕ} [NeZero n] (c : Letter) :
    c.inverse.eval (n := n) = (c.eval)⁻¹ := by
  cases c <;> simp [inverse, Letter.eval, L, R, X]








end LX.Core

end

section
/-! Directed LX words. No inverse generator is included in the alphabet.
The target bound is a proposition, not an axiom or an assumed estimate. -/
namespace LX









@[simp] theorem eval_nil {n : ℕ} [NeZero n] : eval (n := n) [] = 1 := rfl

@[simp] theorem eval_append {n : ℕ} [NeZero n] (u v : List Letter) :
    eval (n := n) (u ++ v) = eval u * eval v := by
  simp [eval]





























end LX

end

section
namespace LX.AffineScan
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem emitted_depth_top_positions_prefix (d : Fin n → ℤ) (h M K : ℕ)
    (hpos : 2 ≤ h) (hmax : ∀ i, backwardDepth d i ≤ h)
    (hhead : backwardDepth d 0 < h)
    (hpositions : ∀ i, backwardDepth d i=h → i.val ≤ M)
    (hprefix : ∀ j ≤ n,(∀ i < j,h-1 ≤ atDepth d i) → j ≤ K)
    (j : ℕ) (hj : 0 < j) (hjn : j < n) :
    emittedDepth d j ≤ h-1 ∧
      (emittedDepth d j=h-1 → j ≤ max M K) := by
  have hval : (j : Fin n).val=j := by simp [Nat.mod_eq_of_lt hjn]
  unfold emittedDepth
  split_ifs with hdesc
  · have hb := hmax (j : Fin n)
    change atDepth d j ≤ h at hb
    constructor
    · omega
    · intro he
      have hh : backwardDepth d (j : Fin n)=h := by
        change atDepth d j=h
        omega
      have hh' := hpositions (j : Fin n) hh
      rw [hval] at hh'
      exact hh'.trans (le_max_left _ _)
  · have hb : prefixMinimum (atDepth d) (j-1) ≤ backwardDepth d 0 := by
      have hh := (prefix_minimum_le_iff (atDepth d) (j-1)
        (prefixMinimum (atDepth d) (j-1))).mp le_rfl 0 (by omega)
      exact hh
    constructor
    · omega
    · intro he
      have hp : ∀ i < j, h-1 ≤ atDepth d i := by
        have hh := (prefix_minimum_le_iff (atDepth d) (j-1) (h-1)).mp (by omega)
        intro i hi
        exact hh i (by omega)
      exact (hprefix j (by omega) hp).trans (le_max_right _ _)




end LX.AffineScan

namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.FiniteCuts LX.Core.AffineLift
variable {n : ℕ} [NeZero n]





end LX.AnchoredPhases

end

namespace LX.AffineScan
end LX.AffineScan
open LX
open LX.AffineScan
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- The loss from late prefix records is bounded by K, independently of n.
The other possible last event belongs to an original maximum-depth token. -/
theorem solution (hn : 2 ≤ n) (d : Fin n → ℤ)
    (hi : Function.Injective (labels d)) (h M K : ℕ) (hpos : 2 ≤ h)
    (hmax : ∀ i, backwardDepth d i ≤ h) (hhead : backwardDepth d 0 < h)
    (hpositions : ∀ i, backwardDepth d i=h → i.val ≤ M)
    (hprefix : ∀ j ≤ n,(∀ i < j,h-1 ≤ atDepth d i) → j ≤ K) :
    scanDeadline d ≤ (h-1)*(n-1)+max M K-1 := by
  have hqueue : queueDeadline (sweep d (n-1)) ≤ (n-1)*(h-2)+max M K := by
    unfold queueDeadline
    apply Finset.sup_le
    intro i _
    rw [first_lap_depth_formula hn d hi i]
    by_cases hi0 : i=0
    · subst i
      simp
    · simp only [ite_eq_right hi0]
      have hip : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi0
      have hb := emitted_depth_top_positions_prefix d h M K (by omega) hmax hhead hpositions hprefix
        i.val hip i.isLt
      by_cases hz : emittedDepth d i.val=0
      · simp only [ite_eq_left hz]
        omega
      · rw [ite_eq_right hz]
        by_cases ht : emittedDepth d i.val=h-1
        · rw [ht]
          have hj := hb.2 ht
          have he : h-1-1=h-2 := by omega
          rw [he]
          omega
        · have hh : emittedDepth d i.val ≤ h-2 := by omega
          have hmul := Nat.mul_le_mul_left (n-1) hh
          have he : emittedDepth d i.val-1+1=emittedDepth d i.val := by omega
          rw [← he,Nat.mul_add,Nat.mul_one] at hmul
          have hj := i.isLt
          omega
  have he : (n-1)+(n-1)*(h-2)=(h-1)*(n-1) := by
    have hh : h-2+1=h-1 := by omega
    calc
      _ = (h-2+1)*(n-1) := by ring
      _ = _ := by rw [hh]
  unfold scanDeadline
  omega
