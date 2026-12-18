-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:56:38.32182+00:00
-- url     : https://prove2.me/submissions/60042b06-fc86-48f0-82a9-f61934f38468

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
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
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006

section
-- module Solutions.OAIQ852BL.Beal_Rate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal

open Filter
open scoped Topology

noncomputable section

namespace Rate

variable (s : Rate)

theorem r_one : s.r 1 = s.base := by rw [r_eq, zpow_one]
theorem log_big' : 10^30 ≤ Real.log (s.r 1) := s.r_one ▸ s.log_big

end Rate

end

end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Ladder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

section

noncomputable section

variable (s : Rate)

theorem step_big : 10^24 ≤ step s := by
  have hr : (res : ℝ) = 10^6 := by norm_num [res]
  rw [step, hr, le_div_iff₀ (by positivity : (0 : ℝ) < 10^6)]
  simpa only [← pow_add] using s.log_big'

theorem one_le_step : 1 ≤ step s := (by norm_num : (1 : ℝ) ≤ 10^24).trans (step_big s)

theorem seam : 2 * ((cap:ℝ) * step s) ≤ exp (step s) := by
  have h0 : 0 ≤ step s := zero_le_one.trans (one_le_step s)
  have hB : 4 * (cap:ℝ) ≤ step s :=
    (show 4 * (cap:ℝ) ≤ 10^24 by norm_num [cap]).trans (step_big s)
  linarith [mul_le_mul_of_nonneg_right hB h0,
    Real.quadratic_le_exp_of_nonneg h0]

theorem f_core {i} (hl : -cap ≤ i) (hh : i ≤ cap) :
    f s i = i * step s := by
  rw [f, dite_eq_right hh.not_gt, dite_eq_right hl.not_gt]

theorem f_tail {i} (hi : cap < i) :
    f s i = exp (f s (i-cap)) := by rw [f, dite_eq_left hi]

theorem f_low {i} (hi : i < -cap) :
    f s i = -exp (f s (-i-cap)) := by
  have hh : ¬ cap < i := by have := cap_pos; omega
  rw [f, dite_eq_right hh, dite_eq_left hi]

@[simp] theorem f_zero : f s 0 = 0 := by
  rw [f_core s (by decide) (by decide), Int.cast_zero, zero_mul]

theorem f_one : f s 1 = step s := by
  rw [f_core s (by decide) (by decide), Int.cast_one, one_mul]

@[simp] theorem f_neg (i) : f s (-i) = -f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h, f_low s (neg_lt_neg h), neg_neg]
  rcases lt_or_ge i (-cap) with h'|h'
  · rw [f_low s h', f_tail s (by omega : cap < -i), neg_neg]
  rw [f_core s h' h, f_core s (neg_le_neg h) (by omega), Int.cast_neg, neg_mul]

theorem f_add_cap {i} (hi : 0 < i) :
    f s (i+cap) = exp (f s i) := by
  rw [f_tail s (by omega : cap < i+cap), add_sub_cancel_right]

theorem f_nonneg {i} (hi : 0 ≤ i) : 0 ≤ f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h]
    positivity
  rw [f_core s ((by decide : -cap ≤ 0).trans hi) h]
  exact mul_nonneg (by exact_mod_cast hi) (zero_le_one.trans (one_le_step s))

theorem one_le_f {i} (hi : 0 < i) : 1 ≤ f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h]
    exact one_le_exp (f_nonneg s (sub_nonneg.mpr h.le))
  rw [f_core s ((by decide : -cap ≤ 0).trans hi.le) h]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  exact one_le_mul_of_one_le_of_one_le hi' (one_le_step s)

theorem gap_aux (i : ℤ) (hi : 0 ≤ i) :
    1 + f s i ≤ f s (i+1) ∧ (cap ≤ i → 2 * f s i ≤ f s (i+1)) := by
  have hc := cap_pos
  rcases lt_or_ge i cap with h|h
  · refine ⟨?_, fun hn => (h.not_ge hn).elim⟩
    rw [f_core s (i := i) (by omega) h.le,
      f_core s (i := i+1) (by omega) (by omega), Int.cast_add, Int.cast_one,
      add_mul, one_mul]
    rw [add_comm]
    gcongr
    exact one_le_step s
  suffices hh : 2 * f s i ≤ f s (i+1) from
    ⟨(by rw [two_mul] at hh
         exact (add_le_add (one_le_f s (hc.trans_le h)) le_rfl).trans hh), fun _ => hh⟩
  rcases h.eq_or_lt with rfl|h
  · rw [add_comm, f_add_cap s zero_lt_one, f_one, f_core s (by decide) le_rfl]
    exact seam s
  have ih := (gap_aux (i-cap) (by omega)).1
  rw [f_tail s h, f_tail s (by omega : cap < i+1), show i+1-cap=i-cap+1 by omega]
  calc
    _ ≤ exp 1 * _ := mul_le_mul_of_nonneg_right
      (by simpa only [one_add_one_eq_two] using add_one_le_exp 1) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr ih
termination_by i.toNat
decreasing_by have := cap_pos; omega

theorem gap (i) : 1 + f s i ≤ f s (i+1) := by
  rcases lt_or_ge i 0 with h|h
  · have t := (gap_aux s (-(i+1)) (by omega)).1
    rw [f_neg, show -(i+1)+1 = -i by omega, f_neg] at t
    linarith
  exact (gap_aux s i h).1

theorem f_strictMono : StrictMono (f s) := by
  apply strictMono_int_of_lt_succ
  intro i
  exact (lt_add_of_pos_left _ zero_lt_one).trans_le (gap s i)

end

end

noncomputable section

variable (s : Rate)

theorem plusCore_bound {i j : ℤ} (hi : i.natAbs ≤ cap.toNat) (hj : j.natAbs ≤ cap.toNat) :
    f s i + f s j ≤ f s (plusCore i j) := by
  have hc := cap_pos
  unfold plusCore
  split
  · refine (add_le_add ((f_strictMono s).monotone (show i ≤ cap by omega))
      ((f_strictMono s).monotone (show j ≤ cap by omega))).trans ?_
    rw [← two_mul]
    exact (gap_aux s cap hc.le).2 le_rfl
  · rw [f_core s (i := i) (by omega) (by omega),
        f_core s (i := j) (by omega) (by omega), ← add_mul, ← Int.cast_add]
    split
    · next h =>
        rw [f_core s le_rfl (by omega : -cap ≤ cap)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le)
          (zero_le_one.trans (one_le_step s))
    · rw [f_core s (i := i+j) (by omega) (by omega)]

theorem plusTail_bound {i j : ℤ} (hi : cap.toNat < i.natAbs) (hj : j.natAbs ≤ i.natAbs) :
    f s i + f s j ≤ f s (plusTail i j) := by
  unfold plusTail
  simp only [beq_iff_eq]
  split
  · next h => rw [h, f_neg, neg_add_cancel, f_zero]
  have hc := cap_pos
  split
  · rcases lt_or_ge i 0 with h|h
    · have h1 : f s j ≤ f s (-(i+1)) :=
        (f_strictMono s).monotone (by omega)
      have h2 := (gap_aux s (-(i+1)) (by omega)).2 (by omega)
      rw [show -(i+1)+1 = -i by omega, f_neg, f_neg] at h2
      rw [f_neg] at h1
      linarith only [h1, h2]
    · have h1 : f s j ≤ f s i := (f_strictMono s).monotone (by omega)
      refine (add_le_add le_rfl h1).trans ?_
      rw [← two_mul]
      exact (gap_aux s i h).2 (by omega)
  · have : f s j ≤ f s 0 := (f_strictMono s).monotone (by omega)
    exact add_le_of_nonpos_right (by simpa using this)

theorem plus_bound (i j : ℤ) :
    f s i + f s j ≤ f s (plus i j) := by
  unfold plus
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h => exact plusCore_bound s h.1 h.2
  split
  · rw [add_comm]
    exact plusTail_bound s (by omega) (by omega)
  exact plusTail_bound s (by omega) (by omega)

end

section
noncomputable section

variable (s : Rate)

theorem L_pos (i) : 0 < L s i := exp_pos _

theorem L_strictMono : StrictMono (L s) := exp_strictMono.comp (f_strictMono s)

theorem L_mul (i j) : L s i * L s j ≤ L s (plus i j) := by
  unfold L
  rw [← exp_add]
  exact exp_le_exp.mpr (plus_bound ..)

theorem L_mul_lower (i j) : L s (-(plus (-i) (-j))) ≤ L s i * L s j := by
  have h := plus_bound s (-i) (-j)
  rw [f_neg, f_neg, ← neg_add] at h
  unfold L
  rw [← exp_add, f_neg]
  exact exp_le_exp.mpr (by simpa only [neg_neg] using neg_le_neg h)

end
end

end OAI.NumberTheory.Beal.Rate.Ladder
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Upper
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Internal ladder rounding lemmas for the rates tactic: signed upper bounds. -/

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

section

namespace U

variable {s : Rate} {x y : ℝ}

theorem B.weaken {u v : U} (h : u.B s x) (hl : u.le v = true) : v.B s x := by
  cases u <;> cases v <;> simp [le, B] at *
  · exact h.trans ((L_strictMono s).monotone hl)
  · exact h.trans (L_pos ..).le
  · exact h
  · exact h.trans ((neg_nonpos.mpr (L_pos ..).le).trans (L_pos ..).le)
  · exact h.trans (neg_nonpos.mpr (L_pos ..).le)
  · exact h.trans (neg_le_neg ((L_strictMono s).monotone hl))

variable {u v : U}

theorem B.max_left (hu : u.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hu.weaken ‹_›
  · exact hu

theorem B.max_right (hv : v.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hv
  next h =>
    apply hv.weaken
    cases u <;> cases v <;> simp [le] at h ⊢ <;> exact h.le

theorem mulNN_B {lx ux uy : U} (hx : 0 ≤ x)
    (l : lx.B s (-x)) (u : ux.B s x) (v : uy.B s y) :
    (mulNN lx ux uy).B s (x*y) := by
  unfold mulNN
  split
  · next h =>
      rw [le_antisymm (u.weaken h) hx, zero_mul]
      exact le_refl _
  cases uy
  case any => trivial
  case pos j =>
    cases ux
    case pos i =>
      exact ((mul_le_mul_of_nonneg_left v hx).trans
        (mul_le_mul_of_nonneg_right u (L_pos ..).le)).trans (L_mul ..)
    all_goals trivial
  case zero => exact mul_nonpos_of_nonneg_of_nonpos hx v
  case neg j =>
    have h : x*y ≤ x * -L s j := mul_le_mul_of_nonneg_left v hx
    have hj := L_pos s j
    cases lx
    case neg i =>
      have hi : L s i ≤ x := neg_le_neg_iff.mp l
      rw [mul_neg] at h
      exact h.trans (neg_le_neg ((L_mul_lower s i j).trans
        (mul_le_mul_of_nonneg_right hi hj.le)))
    all_goals exact h.trans (mul_nonpos_of_nonneg_of_nonpos hx (neg_nonpos.mpr hj.le))

theorem mul_B {lx ux ly uy : U}
    (h1 : lx.B s (-x)) (h2 : ux.B s x) (h3 : ly.B s (-y)) (h4 : uy.B s y) :
    (mul lx ux ly uy).B s (x*y) := by
  have hm (hx : x ≤ 0) : (mulNN ux lx ly).B s (x*y) := by
    rw [← neg_mul_neg]
    exact mulNN_B (neg_nonneg.mpr hx) (by rwa [neg_neg]) h1 h3
  unfold mul
  split
  · next h => exact mulNN_B (neg_nonpos.mp (h1.weaken h)) h1 h2 h4
  split
  · next h => exact hm (h2.weaken h)
  rcases le_total 0 x with hx|hx
  · exact (mulNN_B hx h1 h2 h4).max_left
  · exact (hm hx).max_right

end U
end

end OAI.NumberTheory.Beal.Rate.Ladder
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Internal interval arithmetic lemmas for the rates tactic. -/

section

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

-- Parameter order here fixed for direct proof term construction.
namespace Fits

variable (s : Rate)

variable {s}

theorem neg {x a} (hx : Fits s x a) :
    Fits s (-x) a.neg :=
  ⟨by rw [neg_neg]; exact hx.2, hx.1⟩

theorem mul_q852_oai {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (x*y) (a.mul b) :=
  ⟨by rw [← mul_neg]; exact U.mul_B hx.1 hx.2 hy.neg.1 hy.neg.2,
   U.mul_B hx.1 hx.2 hy.1 hy.2⟩

end Fits

end OAI.NumberTheory.Beal.Rate.Ladder
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852_oai := @OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852_oai
