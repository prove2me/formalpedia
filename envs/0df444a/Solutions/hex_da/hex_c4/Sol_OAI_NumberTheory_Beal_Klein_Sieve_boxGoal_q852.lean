-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Klein.Sieve.boxGoal_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:45:28.702004+00:00
-- url     : https://prove2.me/submissions/4eb79b05-dc06-473f-bbd4-490da3b8109b

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveBoxes
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search the boxes

At fixed z, take 201×201 bits for the full (x,y) square; test vanishing
of q(x,y,z) modulo p by a p×p tile. At survivors try extracting a
Solution. See BoxGoal for what this means.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

namespace Boxes

/-! ### Modular sieve -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem line_eq : line = lineSlow := by delta Add.add BEq.beq Bool.casesOn Decidable.casesOn Decidable.decide HAdd.hAdd HMod.hMod HMul.hMul Mod.mod Mul.mul Nat.cast Nat.decEq Nat.decEq.match_1 Nat.instMod NatCast.natCast Not OAI.NumberTheory.Beal.Klein.Form.q OAI.NumberTheory.Beal.Klein.Form.xxxx OAI.NumberTheory.Beal.Klein.Form.xxxy OAI.NumberTheory.Beal.Klein.Form.xxxz OAI.NumberTheory.Beal.Klein.Form.xxyy OAI.NumberTheory.Beal.Klein.Form.xxyz OAI.NumberTheory.Beal.Klein.Form.xxzz OAI.NumberTheory.Beal.Klein.Form.xyyy OAI.NumberTheory.Beal.Klein.Form.xyyz OAI.NumberTheory.Beal.Klein.Form.xyzz OAI.NumberTheory.Beal.Klein.Form.xzzz OAI.NumberTheory.Beal.Klein.Form.yyyy OAI.NumberTheory.Beal.Klein.Form.yyyz OAI.NumberTheory.Beal.Klein.Form.yyzz OAI.NumberTheory.Beal.Klein.Form.yzzz OAI.NumberTheory.Beal.Klein.Form.zzzz OAI.NumberTheory.Beal.Klein.Sieve.Boxes.line OAI.NumberTheory.Beal.Klein.Sieve.Boxes.lineSlow OAI.NumberTheory.Beal.Klein.Sieve.bits OAI.NumberTheory.Beal.Klein.Vec.x OAI.NumberTheory.Beal.Klein.Vec.y OAI.NumberTheory.Beal.Klein.Vec.z OAI.NumberTheory.Beal.Pair.unionBits OfNat.ofNat instAddNat instBEqOfDecidableEq instDecidableEqNat instHAdd instHMod instHMul instMulNat instNatCastNat instOfNatAtLeastTwo instOfNatNat; (try dsimp only); try rfl

/-! ### Exact test -/

/-! ### Run -/

end Boxes
end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_SieveProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair

/-! ## Bit operations -/

theorem unionBit {n k a : ℕ} {f : ℕ → ℕ} (ha : a < n)
    (h : (f a).testBit k) : (unionBits n f).testBit k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((f n) ||| unionBits n f).testBit k = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases lt_or_eq_of_le (show a ≤ n by omega) with hlt | heq
    · exact .inr (ih hlt)
    · exact .inl (heq ▸ h)

theorem low_eq (n : ℕ) : low n = 2^n - 1 := by
  unfold low
  change (1 <<< n) - 1 = _
  rw [Nat.one_shiftLeft]

theorem testBit_low {n k : ℕ} (hk : k < n) : (low n).testBit k := by
  rw [low_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

theorem shift_test {m k s : ℕ} (h : m.testBit k) :
    (m <<< s).testBit (s+k) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), by simpa using h⟩

private theorem copies_succ {q n w : ℕ} (hq : 0 < q) :
    copies q (n+1) w = 2^q * copies q n w + w := by
  have hp : 2 ≤ 2^q := Nat.one_lt_two_pow (by omega)
  have hf (b : ℕ) : copies q b w =
      (∑ i ∈ Finset.range b, (2^q)^i) * w := by
    rw [Nat.geomSum_eq hp, copies, low_eq, low_eq, pow_mul]
    rfl
  rw [hf, hf, geom_sum_succ, add_mul, mul_assoc, one_mul]

theorem copies_bit {q n w k : ℕ} (hq : 0 < q) (hw : w < 2^q)
    (hk : k < q*n) : (copies q n w).testBit k = w.testBit (k % q) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [Nat.mul_succ] at hk
    rw [copies_succ hq, Nat.testBit_two_pow_mul_add _ hw]
    split
    next h => rw [Nat.mod_eq_of_lt h]
    next h =>
      have he : (k-q)%q = k%q := by
        rw [← Nat.add_mod_right (k-q) q, Nat.sub_add_cancel (by omega)]
      rw [ih (by omega), he]

/-! ## Power-residue masks -/

variable {i j Z : ℕ} {y : ℤ}

/-! ## Sieve and exact tests -/

private theorem not_empty {m k : ℕ} (h : m.testBit k) : m.beq 0 = false := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  rw [← Bool.not_eq_true, Nat.beq_eq]
  exact hm

/-- A bit present through all masks survives sifting. -/
theorem sift_bit {α : Type} {f : α → ℕ} {l : List α} {m k : ℕ}
    (hf : ∀ q ∈ l, (f q).testBit k) (hm : m.testBit k) :
    (sift f l m).testBit k := by
  induction l generalizing m with
  | nil => exact hm
  | cons q l ih =>
    have he : sift f (q :: l) m = sift f l (m &&& f q) := by
      change Bool.rec (motive := fun _ => ℕ)
        (sift f l (m &&& f q)) 0 (m.beq 0) = _
      rw [not_empty hm]
    rw [he]
    apply ih
    · exact fun q' h => hf q' (.tail _ h)
    · rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, hf q (.head ..)⟩

theorem allBits_ok {p : ℕ → Bool} {fuel start m k : ℕ}
    (h : allBits p fuel start m) (hm : m.testBit k) : p (start+k) := by
  induction fuel generalizing start m k with
  | zero =>
    change (m.beq 0 || ((m.beq 1) && p start)) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    have he : m = 1 := Nat.eq_of_beq_eq_true h.1
    rw [he, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
    simpa [hm] using h.2
  | succ fuel ih =>
    let w := 1 <<< fuel
    change (m.beq 0 || (allBits p fuel start (m &&& low w) &&
      allBits p fuel (start+w) (m >>> w))) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    by_cases hk : k < w
    · apply ih h.1
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, testBit_low hk⟩
    · have he : w+(k-w) = k := by omega
      have hm' : (m >>> w).testBit (k-w) := by rw [Nat.testBit_shiftRight, he, hm]
      simpa only [add_assoc, he] using ih h.2 hm'

/-! ## Direct sieve -/

end OAI.NumberTheory.Beal.Pair
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveCommonProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness lemmas for `SieveCommon.lean` -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

theorem tile_bit {period width mask i : ℕ} (hp : 0 < period) (hi : i < width)
    (hb : mask.testBit (i%period)) :
    (tile period width mask).testBit i := by
  rw [tile, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨?_, testBit_low hi⟩
  have hi' : i < period * (width/period + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div width period
    have := Nat.mod_lt width hp
    omega
  have hw : mask &&& low period < 2^period := by
    apply lt_of_le_of_lt Nat.and_le_right
    rw [low_eq]
    have := Nat.two_pow_pos period
    omega
  rw [copies_bit hp hw hi', Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hb, testBit_low (Nat.mod_lt i hp)⟩

theorem bits_bit {n i : ℕ} {f : ℕ → Bool} (hi : i < n) (h : f i) :
    (bits n f).testBit i := by
  unfold bits
  apply unionBit hi
  rw [h, Bool.cond_true]
  change (1 <<< i).testBit i = true
  rw [Nat.one_shiftLeft]
  exact Nat.testBit_two_pow_self

theorem memo_eq (f : ℕ → ℕ) (i : ℕ) : memo f i = f i := rfl

theorem loop_ok {n i : ℕ} {f : ℕ → Bool} (h : loop n f) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (loop n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he ▸ h.2
    exact ih h.1 (by omega)

theorem tasks_ok {α : Type} {check : α → Bool} {l : List α} (h : tasks check l)
    {a : α} (ha : a ∈ l) : check a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    change check b = true ∧ tasks check l at h
    rcases List.mem_cons.mp ha with rfl | hm
    · exact h.1
    · exact ih h.2 hm

theorem cast_res {p : ℕ} (hp : 0 < p) (x : ℤ) : (residue p x : ZMod p) = x := by
  have h : (residue p x : ℤ) = x % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))
  simpa using congrArg (fun v : ℤ => (v : ZMod p)) h

theorem ifPower_ok {d depth y : ℕ} {x : ℤ} {k : ℕ → Bool}
    (h : ifPower d depth x k) (hd : d ≠ 0) (he : (y : ℤ)^d = x) :
    k y := by
  have h0 : ¬ x < 0 := by rw [← he]; exact not_lt_of_ge (pow_nonneg (by omega) _)
  have hn : y^d = x.toNat := by
    rw [← he, ← Nat.cast_pow, Int.toNat_natCast]
  unfold ifPower at h
  dsimp only at h
  generalize bisect d _ depth 0 = a at h
  simp [h0, ← hn] at h
  rcases h with ⟨ha,hk⟩ | ⟨h₁,h₂⟩
  · exact (Nat.pow_left_inj hd).mp ha ▸ hk
  · rcases le_or_gt y a with hy | hy
    · exact (not_lt_of_ge (Nat.pow_le_pow_left hy _) h₁).elim
    · exact (not_lt_of_ge (Nat.pow_le_pow_left hy _) h₂).elim

end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveBoxesProof
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Klein.Mat.add_a _root_.OAI.NumberTheory.Beal.Klein.Mat.add_b _root_.OAI.NumberTheory.Beal.Klein.Mat.add_c _root_.OAI.NumberTheory.Beal.Klein.Mat.cast_a _root_.OAI.NumberTheory.Beal.Klein.Mat.cast_b _root_.OAI.NumberTheory.Beal.Klein.Mat.cast_c _root_.OAI.NumberTheory.Beal.Klein.Mat.map_a _root_.OAI.NumberTheory.Beal.Klein.Mat.map_b _root_.OAI.NumberTheory.Beal.Klein.Mat.map_c _root_.OAI.NumberTheory.Beal.Klein.Mat.mulVec_e1 _root_.OAI.NumberTheory.Beal.Klein.Mat.mulVec_e2 _root_.OAI.NumberTheory.Beal.Klein.Mat.mulVec_e3 _root_.OAI.NumberTheory.Beal.Klein.Mat.mulVec_zero _root_.OAI.NumberTheory.Beal.Klein.Mat.mul_a _root_.OAI.NumberTheory.Beal.Klein.Mat.mul_b _root_.OAI.NumberTheory.Beal.Klein.Mat.mul_c _root_.OAI.NumberTheory.Beal.Klein.Mat.one_a _root_.OAI.NumberTheory.Beal.Klein.Mat.one_b _root_.OAI.NumberTheory.Beal.Klein.Mat.one_c _root_.OAI.NumberTheory.Beal.Klein.Mat.one_mulVec _root_.OAI.NumberTheory.Beal.Klein.Mat.scale_a _root_.OAI.NumberTheory.Beal.Klein.Mat.scale_b _root_.OAI.NumberTheory.Beal.Klein.Mat.scale_c _root_.OAI.NumberTheory.Beal.Klein.Vec.add_x _root_.OAI.NumberTheory.Beal.Klein.Vec.add_y _root_.OAI.NumberTheory.Beal.Klein.Vec.add_z _root_.OAI.NumberTheory.Beal.Klein.Vec.cast_x _root_.OAI.NumberTheory.Beal.Klein.Vec.cast_y _root_.OAI.NumberTheory.Beal.Klein.Vec.cast_z _root_.OAI.NumberTheory.Beal.Klein.Vec.cross_self _root_.OAI.NumberTheory.Beal.Klein.Vec.cross_zero _root_.OAI.NumberTheory.Beal.Klein.Vec.dot_zero _root_.OAI.NumberTheory.Beal.Klein.Vec.e1_x _root_.OAI.NumberTheory.Beal.Klein.Vec.e1_y _root_.OAI.NumberTheory.Beal.Klein.Vec.e1_z _root_.OAI.NumberTheory.Beal.Klein.Vec.e2_x _root_.OAI.NumberTheory.Beal.Klein.Vec.e2_y _root_.OAI.NumberTheory.Beal.Klein.Vec.e2_z _root_.OAI.NumberTheory.Beal.Klein.Vec.e3_x _root_.OAI.NumberTheory.Beal.Klein.Vec.e3_y _root_.OAI.NumberTheory.Beal.Klein.Vec.e3_z _root_.OAI.NumberTheory.Beal.Klein.Vec.map_x _root_.OAI.NumberTheory.Beal.Klein.Vec.map_y _root_.OAI.NumberTheory.Beal.Klein.Vec.map_z _root_.OAI.NumberTheory.Beal.Klein.Vec.neg_x _root_.OAI.NumberTheory.Beal.Klein.Vec.neg_y _root_.OAI.NumberTheory.Beal.Klein.Vec.neg_z _root_.OAI.NumberTheory.Beal.Klein.Vec.one_scale _root_.OAI.NumberTheory.Beal.Klein.Vec.scale_x _root_.OAI.NumberTheory.Beal.Klein.Vec.scale_y _root_.OAI.NumberTheory.Beal.Klein.Vec.scale_z _root_.OAI.NumberTheory.Beal.Klein.Vec.scale_zero _root_.OAI.NumberTheory.Beal.Klein.Vec.sub_x _root_.OAI.NumberTheory.Beal.Klein.Vec.sub_y _root_.OAI.NumberTheory.Beal.Klein.Vec.sub_z _root_.OAI.NumberTheory.Beal.Klein.Vec.zero_cross _root_.OAI.NumberTheory.Beal.Klein.Vec.zero_dot _root_.OAI.NumberTheory.Beal.Klein.Vec.zero_scale _root_.OAI.NumberTheory.Beal.Klein.Vec.zero_x _root_.OAI.NumberTheory.Beal.Klein.Vec.zero_y _root_.OAI.NumberTheory.Beal.Klein.Vec.zero_z
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness of the box sieve -/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve.Boxes
open OAI.NumberTheory.Beal.Pair

private theorem wpos : 0 < width := by decide

private theorem index_lt {i j n : ℕ} (hi : i < width) (hj : j < n) :
    width*j + i < width*n := by
  calc width*j + i < width*j + width := by omega
       _ = width * (j+1) := (Nat.mul_succ ..).symm
       _ ≤ width*n := Nat.mul_le_mul_left _ hj

private theorem plane_bit {p : ℕ} (hp : 0 < p) {A : Form ℤ} {z : ℤ}
    {i j : ℕ} (hi : i < width) (hj : j < width)
    (hq : A.q ⟨coord i, coord j, z⟩ = 0) :
    (plane p A z).testBit (width*j + i) := by
  have hj' := Nat.mod_lt j hp
  rw [plane, memo_eq]
  dsimp only
  apply tile_bit (Nat.mul_pos wpos hp) (index_lt hi hj)
  rw [← Nat.mod_add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (index_lt hi hj')]
  apply unionBit hj'
  apply shift_test
  apply tile_bit hp hi
  rw [line_eq, lineSlow]
  apply bits_bit (Nat.mod_lt i hp)
  rw [beq_iff_eq, ← ZMod.val_natCast]
  have h := congrArg (fun n : ℤ => (n : ZMod p)) hq
  refine Eq.trans ?_ (@ZMod.val_zero p)
  apply congrArg ZMod.val
  simpa [Form.q, Form.map, cast_res hp, coord, sub_eq_add_neg] using h

private theorem sieve_bit {A : Form ℤ} {z : ℤ}
    {i j : ℕ} (hi : i < width) (hj : j < width)
    (hq : A.q ⟨coord i, coord j, z⟩ = 0) :
    (sieve A z).testBit (width*j + i) := by
  unfold sieve
  apply sift_bit _ (testBit_low (index_lt hi hj))
  intro p _
  exact plane_bit (by omega) hi hj hq

private theorem ifQuot_ok {x d y : ℤ} {k : ℤ → Bool} (h : ifQuot x d k)
    (hy : y ≠ 0) (he : x = y*d) : k y := by
  rw [ifQuot, Bool.and_eq_true] at h
  have hd : d ≠ 0 := by simpa using h.1
  simpa [he, hy, hd, Int.mul_ediv_cancel y hd] using h.2

private theorem reject_ok {b : Box} {P : Vec ℤ} (s : Solution)
    (h : reject b P)
    (hd : (P.content : ℤ) ∣ b.d)
    (hq : b.A.q P = 0)
    (hz : b.A.h P * b.d ^ 2 = s.z * b.g ^ 3)
    (hv : b.A.t9 P * b.d ^ 6 = 9 * s.v * b.g ^ 8) : False := by
  rw [reject, Int.emod_eq_zero_of_dvd hd, hq] at h
  simp only [bne_self_eq_false, Bool.false_or] at h
  have h' := ifQuot_ok h s.z0 hz
  rw [mul_comm 9, mul_assoc] at hv
  have h'' := ifQuot_ok h' s.v0 hv
  have hu : (s.u.natAbs : ℤ)^4 = s.z^7 - s.v^3 := by
    have he : Even (4 : ℕ) := ⟨2,rfl⟩
    rw [Int.natCast_natAbs, he.pow_abs]
    exact eq_sub_of_add_eq s.eqn
  have hf := ifPower_ok h'' (by decide) hu
  have hc : s.u.natAbs.gcd s.v.natAbs = 1 := s.gcd
  simp [s.u0, hc] at hf

private theorem index_exists {x : ℤ} (hx : x.natAbs ≤ 100) :
    ∃ i < width, coord i = x :=
  ⟨(x+100).toNat, by unfold width; omega, by unfold coord; omega⟩

theorem sound (hr : Run) : BoxGoal := by
  rintro b hb s ⟨x,y,z⟩
  dsimp only
  intro hx hy hz hd hq hh ht
  obtain ⟨i,hi,rfl⟩ := index_exists hx
  obtain ⟨j,hj,rfl⟩ := index_exists hy
  obtain ⟨k,hk,rfl⟩ := index_exists hz
  apply reject_ok s _ hd hq hh ht
  unfold Run at hr
  have hc := tasks_ok hr hb
  unfold check at hc
  have hc' := loop_ok hc hk
  unfold checkPlane at hc'
  have hp := allBits_ok hc' (sieve_bit hi hj hq)
  rwa [zero_add, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div wpos,
    Nat.div_eq_of_lt hi, add_zero] at hp

end OAI.NumberTheory.Beal.Klein.Sieve.Boxes
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveVerifyBoxes
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Verification by kernel reduction, task by task. -/

namespace OAI.NumberTheory.Beal.Klein.Sieve.Boxes

set_option Elab.async false
set_option maxHeartbeats 0

theorem verified : Run := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | decide +kernel

end OAI.NumberTheory.Beal.Klein.Sieve.Boxes
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Sieve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The syzygy sieve and box sieve for (3,4,7)

-/

namespace OAI.NumberTheory.Beal.Klein.Sieve

theorem boxGoal_q852_oai : BoxGoal := Boxes.sound Boxes.verified

end OAI.NumberTheory.Beal.Klein.Sieve
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Klein.Sieve.boxGoal_q852_oai := @OAI.NumberTheory.Beal.Klein.Sieve.boxGoal_q852_oai
