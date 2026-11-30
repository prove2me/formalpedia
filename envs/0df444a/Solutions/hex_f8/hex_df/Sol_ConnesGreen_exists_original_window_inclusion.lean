-- Prove2me | solution 1 for ConnesGreen.exists_original_window_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @waitingintime
-- created : 2026-10-07T14:13:40.422522+00:00
-- url     : https://prove2.me/submissions/3f1da1f5-c0db-4917-a284-2dd63f73e924

import Definitions.hex_12.hex_8e.Def_ConnesGreen_canonical_model
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex MeasureTheory Set ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical Topology Interval ComplexConjugate
noncomputable section
namespace WeilDefect
attribute [local instance 1100] NormedSpace.complexToReal
open Filter Set Bornology
theorem hasDerivAt_realExpMode (freq : ℂ) (x : ℝ) :
    HasDerivAt (realExpMode freq) (freq * realExpMode freq x) x := by
  have hcomplex :
      HasDerivAt
        (fun z : ℂ => Complex.exp (z * freq))
        (freq * Complex.exp ((x : ℂ) * freq))
        (x : ℂ) := by
    have h :=
      hasDerivAt_exp_smul_const' (𝕂 := ℂ) (𝔸 := ℂ) freq (x : ℂ)
    simpa [← Complex.exp_eq_exp_ℂ, smul_eq_mul] using h
  change HasDerivAt
    (fun y : ℝ => Complex.exp ((y : ℂ) * freq))
    (freq * Complex.exp ((x : ℂ) * freq))
    x
  exact hcomplex.comp_ofReal

theorem iteratedDeriv_realExpMode (k : ℕ) (freq : ℂ) :
    iteratedDeriv k (realExpMode freq) =
      fun x : ℝ => freq ^ k * realExpMode freq x := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have h :=
        (hasDerivAt_realExpMode freq x).const_mul (freq ^ k)
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h.deriv

theorem contDiffAt_const_mul_realExpMode
    (k : ℕ) (c freq : ℂ) (x : ℝ) :
    ContDiffAt ℝ k (fun y : ℝ => c * realExpMode freq y) x := by
  change ContDiffAt ℝ k (fun y => c * Complex.exp (Complex.ofRealCLM y * freq)) x
  fun_prop

noncomputable def problemOneDenominator (freq : ℂ) : ℂ :=
  (1 / 4 : ℂ) - freq ^ 2

theorem problemOneL_realExpMode (freq : ℂ) (x : ℝ) :
    problemOneL (realExpMode freq) x =
      problemOneDenominator freq * realExpMode freq x := by
  simp [problemOneL, problemOneDenominator, iteratedDeriv_realExpMode]
  ring

theorem problemOneL_const_mul
    (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    problemOneL (fun y => c * f y) x =
      c * problemOneL f x := by
  simp [problemOneL, iteratedDeriv_const_mul_field]
  ring

theorem problemOneL_const_mul_realExpMode
    (c freq : ℂ) (x : ℝ) :
    problemOneL (fun y => c * realExpMode freq y) x =
      c * problemOneDenominator freq * realExpMode freq x := by
  rw [problemOneL_const_mul, problemOneL_realExpMode]
  ring

theorem problemOneL_add
    (f g : ℝ → ℂ) (x : ℝ)
    (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    problemOneL (f + g) x =
      problemOneL f x + problemOneL g x := by
  simp [problemOneL, iteratedDeriv_add hf hg]
  ring

theorem problemOneDenominator_problemOneFreq (gamma : ℂ) :
    problemOneDenominator (problemOneFreq gamma) =
      problemOneGreenDenom gamma := by
  simp [problemOneDenominator, problemOneFreq, problemOneGreenDenom, mul_pow, Complex.I_sq]

theorem dirichletRightReal_neg (t : ℝ) :
    dirichletRightReal t (-t) = 0 := by
  simp [dirichletRightReal]

theorem dirichletLeftReal_pos (t : ℝ) :
    dirichletLeftReal t t = 0 := by
  simp [dirichletLeftReal]

theorem dirichletRightReal_pos
    (t : ℝ) (ht : t ≠ 0) :
    dirichletRightReal t t = 1 := by
  have hs : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht
  simp [dirichletRightReal, hs]

theorem dirichletLeftReal_neg
    (t : ℝ) (ht : t ≠ 0) :
    dirichletLeftReal t (-t) = 1 := by
  have hs : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht
  simp [dirichletLeftReal, hs]

theorem dirichletRightBasis_neg (t : ℝ) :
    dirichletRightBasis t (-t) = 0 := by
  simp [dirichletRightBasis, dirichletRightReal_neg]

theorem dirichletLeftBasis_pos (t : ℝ) :
    dirichletLeftBasis t t = 0 := by
  simp [dirichletLeftBasis, dirichletLeftReal_pos]

theorem dirichletRightBasis_pos
    (t : ℝ) (ht : t ≠ 0) :
    dirichletRightBasis t t = 1 := by
  simp [dirichletRightBasis, dirichletRightReal_pos t ht]

theorem dirichletLeftBasis_neg
    (t : ℝ) (ht : t ≠ 0) :
    dirichletLeftBasis t (-t) = 1 := by
  simp [dirichletLeftBasis, dirichletLeftReal_neg t ht]

theorem hasDerivAt_dirichletRightReal
    (t x : ℝ) :
    HasDerivAt
      (dirichletRightReal t)
      (Real.cosh ((t + x) / 2) / (2 * Real.sinh t))
      x := by
  have hinner : HasDerivAt (fun y : ℝ => (t + y) / 2) (1 / 2 : ℝ) x := by
    simpa only [Pi.add_apply, id_eq, zero_add] using
      ((hasDerivAt_const x t).add (hasDerivAt_id x)).div_const 2
  have h := hinner.sinh.div_const (Real.sinh t)
  have he : Real.cosh ((t + x) / 2) * (1 / 2) / Real.sinh t =
      Real.cosh ((t + x) / 2) / (2 * Real.sinh t) := by ring
  rw [he] at h
  exact h

theorem hasDerivAt_dirichletRightReal_deriv
    (t x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        Real.cosh ((t + y) / 2) / (2 * Real.sinh t))
      ((1 / 4 : ℝ) * dirichletRightReal t x)
      x := by
  have hinner : HasDerivAt (fun y : ℝ => (t + y) / 2) (1 / 2 : ℝ) x := by
    simpa only [Pi.add_apply, id_eq, zero_add] using
      ((hasDerivAt_const x t).add (hasDerivAt_id x)).div_const 2
  have h := hinner.cosh.div_const (2 * Real.sinh t)
  have he : (Real.sinh ((t + x) / 2) * (1 / 2)) / (2 * Real.sinh t) =
      (1 / 4 : ℝ) * dirichletRightReal t x := by
    unfold dirichletRightReal
    ring
  rw [he] at h
  exact h

theorem hasDerivAt_dirichletLeftReal
    (t x : ℝ) :
    HasDerivAt
      (dirichletLeftReal t)
      (-Real.cosh ((t - x) / 2) / (2 * Real.sinh t))
      x := by
  have hinner : HasDerivAt (fun y : ℝ => (t - y) / 2) (-1 / 2 : ℝ) x := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using
      ((hasDerivAt_const x t).sub (hasDerivAt_id x)).div_const 2
  have h := hinner.sinh.div_const (Real.sinh t)
  have he : Real.cosh ((t - x) / 2) * (-1 / 2) / Real.sinh t =
      -Real.cosh ((t - x) / 2) / (2 * Real.sinh t) := by ring
  rw [he] at h
  exact h

theorem hasDerivAt_dirichletLeftReal_deriv
    (t x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        -Real.cosh ((t - y) / 2) / (2 * Real.sinh t))
      ((1 / 4 : ℝ) * dirichletLeftReal t x)
      x := by
  have hinner : HasDerivAt (fun y : ℝ => (t - y) / 2) (-1 / 2 : ℝ) x := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using
      ((hasDerivAt_const x t).sub (hasDerivAt_id x)).div_const 2
  have h := hinner.cosh.neg.div_const (2 * Real.sinh t)
  have he : (-(Real.sinh ((t - x) / 2) * (-1 / 2))) / (2 * Real.sinh t) =
      (1 / 4 : ℝ) * dirichletLeftReal t x := by
    unfold dirichletLeftReal
    ring
  rw [he] at h
  exact h

theorem hasDerivAt_dirichletRightBasis
    (t x : ℝ) :
    HasDerivAt
      (dirichletRightBasis t)
      ((Real.cosh ((t + x) / 2) / (2 * Real.sinh t) : ℝ) : ℂ)
      x := by
  change HasDerivAt
    (fun y : ℝ => (dirichletRightReal t y : ℂ))
    ((Real.cosh ((t + x) / 2) / (2 * Real.sinh t) : ℝ) : ℂ) x
  exact (hasDerivAt_dirichletRightReal t x).ofReal_comp

theorem hasDerivAt_dirichletLeftBasis
    (t x : ℝ) :
    HasDerivAt
      (dirichletLeftBasis t)
      ((-Real.cosh ((t - x) / 2) / (2 * Real.sinh t) : ℝ) : ℂ)
      x := by
  change HasDerivAt
    (fun y : ℝ => (dirichletLeftReal t y : ℂ))
    ((-Real.cosh ((t - x) / 2) / (2 * Real.sinh t) : ℝ) : ℂ) x
  exact (hasDerivAt_dirichletLeftReal t x).ofReal_comp

theorem iteratedDeriv_two_dirichletRightBasis
    (t x : ℝ) :
    iteratedDeriv 2 (dirichletRightBasis t) x =
      (1 / 4 : ℂ) * dirichletRightBasis t x := by
  have h1 :
      deriv (dirichletRightBasis t) =
        fun y : ℝ =>
          ((Real.cosh ((t + y) / 2) / (2 * Real.sinh t) : ℝ) : ℂ) := by
    funext y
    exact (hasDerivAt_dirichletRightBasis t y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have h2 :=
    (hasDerivAt_dirichletRightReal_deriv t x).ofReal_comp
  simpa [dirichletRightBasis] using h2.deriv

theorem iteratedDeriv_two_dirichletLeftBasis
    (t x : ℝ) :
    iteratedDeriv 2 (dirichletLeftBasis t) x =
      (1 / 4 : ℂ) * dirichletLeftBasis t x := by
  have h1 :
      deriv (dirichletLeftBasis t) =
        fun y : ℝ =>
          ((-Real.cosh ((t - y) / 2) / (2 * Real.sinh t) : ℝ) : ℂ) := by
    funext y
    exact (hasDerivAt_dirichletLeftBasis t y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have h2 :=
    (hasDerivAt_dirichletLeftReal_deriv t x).ofReal_comp
  simpa [dirichletLeftBasis] using h2.deriv

theorem problemOneL_dirichletRightBasis (t x : ℝ) :
    problemOneL (dirichletRightBasis t) x = 0 := by
  rw [problemOneL, iteratedDeriv_two_dirichletRightBasis]
  ring

theorem problemOneL_dirichletLeftBasis (t x : ℝ) :
    problemOneL (dirichletLeftBasis t) x = 0 := by
  rw [problemOneL, iteratedDeriv_two_dirichletLeftBasis]
  ring

theorem dirichletProblemOneColumn_pos
    (t : ℝ) (gamma : ℂ) (ht : t ≠ 0) :
    dirichletProblemOneColumn t gamma t = 0 := by
  simp [dirichletProblemOneColumn,
    dirichletRightBasis_pos t ht, dirichletLeftBasis_pos]

theorem dirichletProblemOneColumn_neg
    (t : ℝ) (gamma : ℂ) (ht : t ≠ 0) :
    dirichletProblemOneColumn t gamma (-t) = 0 := by
  simp [dirichletProblemOneColumn,
    dirichletRightBasis_neg, dirichletLeftBasis_neg t ht]

theorem contDiffAt_dirichletRightBasis
    (k : ℕ) (t x : ℝ) :
    ContDiffAt ℝ k (dirichletRightBasis t) x := by
  have hreal : ContDiffAt ℝ k (dirichletRightReal t) x := by
    unfold dirichletRightReal
    fun_prop
  have hcoe :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  change ContDiffAt ℝ k
    (Complex.ofRealCLM ∘ dirichletRightReal t) x
  exact hcoe

theorem contDiffAt_dirichletLeftBasis
    (k : ℕ) (t x : ℝ) :
    ContDiffAt ℝ k (dirichletLeftBasis t) x := by
  have hreal : ContDiffAt ℝ k (dirichletLeftReal t) x := by
    unfold dirichletLeftReal
    fun_prop
  have hcoe :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  change ContDiffAt ℝ k
    (Complex.ofRealCLM ∘ dirichletLeftReal t) x
  exact hcoe

theorem problemOneL_dirichletProblemOneColumn
    (t x : ℝ) (gamma : ℂ)
    (hden : problemOneGreenDenom gamma ≠ 0) :
    problemOneL (dirichletProblemOneColumn t gamma) x =
      realExpMode (problemOneFreq gamma) x := by
  let q := problemOneGreenQ gamma
  let f0 : ℝ → ℂ :=
    fun y => q * realExpMode (problemOneFreq gamma) y
  let fR : ℝ → ℂ :=
    fun y =>
      (-q * realExpMode (problemOneFreq gamma) t) * dirichletRightBasis t y
  let fL : ℝ → ℂ :=
    fun y =>
      (-q * realExpMode (problemOneFreq gamma) (-t)) * dirichletLeftBasis t y
  have hq :
      q * problemOneDenominator (problemOneFreq gamma) = 1 := by
    dsimp [q, problemOneGreenQ]
    rw [problemOneDenominator_problemOneFreq]
    exact inv_mul_cancel₀ hden
  have hf0 : ContDiffAt ℝ 2 f0 x := by
    simpa [f0] using
      contDiffAt_const_mul_realExpMode 2 q (problemOneFreq gamma) x
  have hfR : ContDiffAt ℝ 2 fR x := by
    exact (contDiff_const.contDiffAt.mul
      (contDiffAt_dirichletRightBasis 2 t x))
  have hfL : ContDiffAt ℝ 2 fL x := by
    exact (contDiff_const.contDiffAt.mul
      (contDiffAt_dirichletLeftBasis 2 t x))
  have hcol :
      dirichletProblemOneColumn t gamma = f0 + fR + fL := by
    funext y
    rfl
  rw [hcol]
  rw [problemOneL_add (f0 + fR) fL x (hf0.add hfR) hfL]
  rw [problemOneL_add f0 fR x hf0 hfR]
  have h0 :
      problemOneL f0 x =
        realExpMode (problemOneFreq gamma) x := by
    rw [show f0 =
      fun y => q * realExpMode (problemOneFreq gamma) y by rfl]
    rw [problemOneL_const_mul_realExpMode, hq, one_mul]
  have hR : problemOneL fR x = 0 := by
    rw [show fR =
      fun y => (-q * realExpMode (problemOneFreq gamma) t) *
        dirichletRightBasis t y by rfl]
    rw [problemOneL_const_mul, problemOneL_dirichletRightBasis, mul_zero]
  have hL : problemOneL fL x = 0 := by
    rw [show fL =
      fun y => (-q * realExpMode (problemOneFreq gamma) (-t)) *
        dirichletLeftBasis t y by rfl]
    rw [problemOneL_const_mul, problemOneL_dirichletLeftBasis, mul_zero]
  rw [h0, hR, hL, add_zero, add_zero]

theorem contDiff_dirichletProblemOneColumn
    (t : ℝ) (gamma : ℂ) :
    ContDiff ℝ 2 (dirichletProblemOneColumn t gamma) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let q := problemOneGreenQ gamma
  let f0 : ℝ → ℂ :=
    fun y => q * realExpMode (problemOneFreq gamma) y
  let fR : ℝ → ℂ :=
    fun y =>
      (-q * realExpMode (problemOneFreq gamma) t) *
        dirichletRightBasis t y
  let fL : ℝ → ℂ :=
    fun y =>
      (-q * realExpMode (problemOneFreq gamma) (-t)) *
        dirichletLeftBasis t y
  have hf0 : ContDiffAt ℝ 2 f0 x := by
    simpa [f0] using
      contDiffAt_const_mul_realExpMode 2 q (problemOneFreq gamma) x
  have hfR : ContDiffAt ℝ 2 fR x := by
    exact
      (contDiff_const.contDiffAt.mul
        (contDiffAt_dirichletRightBasis 2 t x))
  have hfL : ContDiffAt ℝ 2 fL x := by
    exact
      (contDiff_const.contDiffAt.mul
        (contDiffAt_dirichletLeftBasis 2 t x))
  have hcol :
      dirichletProblemOneColumn t gamma = f0 + fR + fL := by
    funext y
    rfl
  rw [hcol]
  exact (hf0.add hfR).add hfL

end WeilDefect

namespace WeilDefect.ConnesNative
open WeilDefect
def dirichletTestAnalysis (t : ℝ) (γ : ℂ) (g : ℝ → ℂ) : ℂ :=
  ∫ x in -t..t,
    star (iteratedDeriv 1 (dirichletProblemOneColumn t γ) x) * iteratedDeriv 1 g x +
      (1 / 4 : ℂ) * star (dirichletProblemOneColumn t γ x) * g x

theorem dirichletTestAnalysis_eq_source (t : ℝ) (_ht : 0 < t)
    (γ : ℂ) (hden : problemOneGreenDenom γ ≠ 0)
    (g : ℝ → ℂ) (hg : SupportedTest t g) :
    dirichletTestAnalysis t γ g =
      ∫ x in -t..t, star (realExpMode (problemOneFreq γ) x) * g x := by
  let F := dirichletProblemOneColumn t γ
  let dF := iteratedDeriv 1 F
  let ddF := iteratedDeriv 2 F
  let dg := iteratedDeriv 1 g
  have hF : ContDiff ℝ 2 F := contDiff_dirichletProblemOneColumn t γ
  have hdF : Continuous dF := hF.continuous_iteratedDeriv 1 (by norm_num)
  have hddF : Continuous ddF := hF.continuous_iteratedDeriv 2 (by norm_num)
  have hgc : Continuous g := hg.1.1.continuous
  have hdg : Continuous dg := hg.1.1.continuous_iteratedDeriv 1 (by simp)
  have hgder : ∀ x, HasDerivAt g (dg x) x := by
    intro x
    simpa [dg, iteratedDeriv_one] using
      (hg.1.1.differentiable (by simp) x).hasDerivAt
  have hFder : ∀ x, HasDerivAt dF (ddF x) x := by
    intro x
    have h := (hF.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
    simpa [dF, ddF, iteratedDeriv_succ] using h
  have hb : g t = 0 ∧ g (-t) = 0 := by
    constructor <;> by_contra hn
    · have h := hg.2 (subset_tsupport g hn)
      exact (lt_irrefl t) h.2
    · have h := hg.2 (subset_tsupport g hn)
      exact (lt_irrefl (-t)) h.1
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -t) (b := t) (u := fun x => star (dF x)) (v := g)
    (u' := fun x => star (ddF x)) (v' := dg)
    hdF.star.continuousOn hgc.continuousOn
    (fun x _ => (hFder x).star) (fun x _ => hgder x)
    (hddF.star.intervalIntegrable (-t) t) (hdg.intervalIntegrable (-t) t)
  simp only [hb.1, hb.2, mul_zero, sub_zero, zero_sub] at hip
  have hmass : IntervalIntegrable (fun x => (1 / 4 : ℂ) * star (F x) * g x)
      volume (-t) t :=
    ((continuous_const.mul hF.continuous.star).mul hgc).intervalIntegrable _ _
  have hdd : IntervalIntegrable (fun x => star (ddF x) * g x) volume (-t) t :=
    (hddF.star.mul hgc).intervalIntegrable _ _
  have hgrad : IntervalIntegrable (fun x => star (dF x) * dg x) volume (-t) t :=
    (hdF.star.mul hdg).intervalIntegrable _ _
  have hsrc : ∀ x, star (realExpMode (problemOneFreq γ) x) * g x =
      -(star (ddF x) * g x) + (1 / 4 : ℂ) * star (F x) * g x := by
    intro x
    have h := (problemOneL_dirichletProblemOneColumn t x γ hden).symm
    change realExpMode (problemOneFreq γ) x = -ddF x + (1 / 4 : ℂ) * F x at h
    rw [h]
    simp
    ring
  unfold dirichletTestAnalysis
  change (∫ x in -t..t, star (dF x) * dg x + (1 / 4 : ℂ) * star (F x) * g x) = _
  rw [intervalIntegral.integral_add hgrad hmass, hip]
  rw [intervalIntegral.integral_congr (fun x _ => hsrc x)]
  simpa only [Pi.neg_apply, intervalIntegral.integral_neg] using
    (intervalIntegral.integral_add hdd.neg hmass).symm

theorem reflected_ordinate_denominator_ne_zero (z : ℂ) (hz : IsCriticalZero z) :
    problemOneGreenDenom (-I * (mirror z - 1 / 2)) ≠ 0 := by
  have hfactor : problemOneGreenDenom (-I * (mirror z - 1 / 2)) =
      star z * (1 - star z) := by
    simp [problemOneGreenDenom, mirror, mul_pow, Complex.I_sq]
    ring
  rw [hfactor]
  apply mul_ne_zero
  · intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [hz.2.1]
  · intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [hz.2.2]

theorem dirichlet_source_pairing_eq_analysis (t : ℝ) (ht : 0 < t)
    (γ : ℂ) (g : ℝ → ℂ) (hg : IsTest g) :
    (∫ x in -t..t, star (dirichletProblemOneColumn t γ x) * problemOneL g x) =
      dirichletTestAnalysis t γ g := by
  let F := dirichletProblemOneColumn t γ
  let dF := iteratedDeriv 1 F
  let dg := iteratedDeriv 1 g
  let ddg := iteratedDeriv 2 g
  have hF := contDiff_dirichletProblemOneColumn t γ
  have hdF : Continuous dF := hF.continuous_iteratedDeriv 1 (by norm_num)
  have hdg : Continuous dg := hg.1.continuous_iteratedDeriv 1 (by simp)
  have hddg : Continuous ddg := hg.1.continuous_iteratedDeriv 2 (by norm_cast <;> simp)
  have hFder : ∀ x, HasDerivAt F (dF x) x := by
    intro x
    simpa [dF, iteratedDeriv_one] using (hF.differentiable (by norm_num) x).hasDerivAt
  have hgder : ∀ x, HasDerivAt dg (ddg x) x := by
    intro x
    simpa [dg, ddg, iteratedDeriv_succ] using
      (hg.1.differentiable_iteratedDeriv 1 (by simp) x).hasDerivAt
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -t) (b := t) (u := fun x => star (F x)) (v := dg)
    (u' := fun x => star (dF x)) (v' := ddg)
    hF.continuous.star.continuousOn hdg.continuousOn
    (fun x _ => (hFder x).star) (fun x _ => hgder x)
    (hdF.star.intervalIntegrable (-t) t) (hddg.intervalIntegrable (-t) t)
  have hb : F t = 0 ∧ F (-t) = 0 :=
    ⟨dirichletProblemOneColumn_pos t γ ht.ne', dirichletProblemOneColumn_neg t γ ht.ne'⟩
  simp only [hb.1, hb.2, star_zero, zero_mul, sub_zero, zero_sub] at hip
  have hmass : IntervalIntegrable (fun x => (1 / 4 : ℂ) * star (F x) * g x)
      volume (-t) t :=
    ((continuous_const.mul hF.continuous.star).mul hg.1.continuous).intervalIntegrable _ _
  have hdd : IntervalIntegrable (fun x => star (F x) * ddg x) volume (-t) t :=
    (hF.continuous.star.mul hddg).intervalIntegrable _ _
  have hgrad : IntervalIntegrable (fun x => star (dF x) * dg x) volume (-t) t :=
    (hdF.star.mul hdg).intervalIntegrable _ _
  have heq : ∀ x, star (F x) * problemOneL g x =
      -(star (F x) * ddg x) + (1 / 4 : ℂ) * star (F x) * g x := by
    intro x
    simp [problemOneL, ddg]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => heq x)]
  have hadd := intervalIntegral.integral_add hdd.neg hmass
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hadd
  rw [hadd, hip, neg_neg]
  exact (intervalIntegral.integral_add hgrad hmass).symm

theorem problemOneL_supported (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    SupportedTest t (problemOneL g) := by
  have hd : iteratedDeriv 2 g = deriv (deriv g) := by
    simp [iteratedDeriv_succ, iteratedDeriv_one]
  have hs : tsupport (iteratedDeriv 2 g) ⊆ tsupport g := by
    rw [hd]
    exact tsupport_deriv_subset.trans tsupport_deriv_subset
  have hcompact : HasCompactSupport (iteratedDeriv 2 g) := by
    rw [hd]
    exact hg.1.2.deriv.deriv
  have hts : tsupport (problemOneL g) ⊆ tsupport g := by
    apply closure_minimal ?_ (isClosed_tsupport g)
    intro x hx
    by_contra hn
    have h0 := image_eq_zero_of_notMem_tsupport hn
    have h2 := image_eq_zero_of_notMem_tsupport (fun h => hn (hs h))
    exact hx (by simp [problemOneL, h0, h2])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hder : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 g) := by
      rw [hd]
      exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg.1.1).2).2
    exact hder.neg.add (contDiff_const.mul hg.1.1)
  · exact hcompact.neg.add hg.1.2.mul_left
  · exact hts.trans hg.2

end WeilDefect.ConnesNative

namespace ConnesGreen
theorem sourceLift_inner (t : ℝ) (f : WindowL2 t) (h : Physical t) :
    ⟪sourceLift t f, h⟫_ℂ = (2 : ℂ) * ⟪f, (h : Ambient t) 1⟫_ℂ := by
  rw [sourceLift, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  simp [sourceLoad, PiLp.inner_apply, Fin.sum_univ_two, inner_smul_left,
    map_ofNat]

end ConnesGreen
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

/-- All continuous native sources and columns are valid L2 inputs on a finite
window, so the total extension used in the model is never invoked there. -/
theorem continuous_window_memLp (t : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f 2 (windowMeasure t) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).integrableOn_Icc

theorem actual_source_memLp (t : ℝ) (ρ : CriticalZeros) :
    MemLp (actualGreenSource ρ) 2 (windowMeasure t) := by
  apply continuous_window_memLp
  unfold actualGreenSource realExpMode
  fun_prop

theorem greenColumn_energyDomain (t : ℝ) (ρ : CriticalZeros) :
    EnergyDomain t (greenColumn t ρ) := by
  have hc : ContDiff ℝ 2 (greenColumn t ρ) :=
    contDiff_dirichletProblemOneColumn t (actualGreenOrdinate ρ)
  exact ⟨continuous_window_memLp _ _ hc.continuous,
    continuous_window_memLp _ _ (hc.continuous_iteratedDeriv 1 (by norm_num))⟩

theorem supported_energyDomain (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    EnergyDomain t g :=
  ⟨continuous_window_memLp _ _ hg.1.1.continuous,
    continuous_window_memLp _ _ (hg.1.1.continuous_iteratedDeriv 1 (by simp))⟩

theorem supported_L_memLp (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    MemLp (problemOneL g) 2 (windowMeasure t) := by
  apply continuous_window_memLp
  exact (problemOneL_supported t g hg).1.1.continuous

theorem supported_energy_mem (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    energyVector t g ∈ energySubspace t := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨⟨g, hg⟩, rfl⟩

theorem supported_Green_product_integrable (t : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest t g) (ρ : CriticalZeros) :
    IntervalIntegrable (fun x => star (greenColumn t ρ x) * problemOneL g x)
      volume (-t) t := by
  have hc : Continuous (greenColumn t ρ) :=
    (contDiff_dirichletProblemOneColumn t (actualGreenOrdinate ρ)).continuous
  exact (hc.star.mul (problemOneL_supported t g hg).1.1.continuous).intervalIntegrable _ _

end ConnesGreen

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

instance windowMeasure_finite (t : ℝ) : IsFiniteMeasure (windowMeasure t) := by
  unfold windowMeasure
  infer_instance

theorem windowL2_inner (t : ℝ) (f g : ℝ → ℂ)
    (hf : MemLp f 2 (windowMeasure t)) (hg : MemLp g 2 (windowMeasure t)) :
    ⟪windowL2 t f, windowL2 t g⟫_ℂ =
      ∫ x, star (f x) * g x ∂windowMeasure t := by
  simp only [windowL2, dif_pos hf, dif_pos hg, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, RCLike.inner_apply, mul_comm]

/-- A smooth dual probe of the energy graph; this is not a replacement for
the original admissible-test class or a change to the physical carrier. -/
def derivativeProbe (t : ℝ) (φ : ℝ → ℂ) : Ambient t :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then windowL2 t φ else (2 : ℂ) • windowL2 t (iteratedDeriv 1 φ))

theorem supported_endpoints_zero (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    g t = 0 ∧ g (-t) = 0 := by
  constructor <;> by_contra hn
  · exact (lt_irrefl t) (hg.2 (subset_tsupport g hn)).2
  · exact (lt_irrefl (-t)) (hg.2 (subset_tsupport g hn)).1

theorem derivativeProbe_inner_energy (t : ℝ) (ht : 0 < t)
    (φ g : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) (hg : SupportedTest t g) :
    ⟪derivativeProbe t φ, energyVector t g⟫_ℂ = 0 := by
  have hφd : Continuous (iteratedDeriv 1 φ) :=
    hφ.continuous_iteratedDeriv 1 (by norm_num)
  have hgd : Continuous (iteratedDeriv 1 g) :=
    hg.1.1.continuous_iteratedDeriv 1 (by simp)
  have hφlp := continuous_window_memLp t φ hφ.continuous
  have hφdlp := continuous_window_memLp t _ hφd
  have hglp := (supported_energyDomain t g hg).1
  have hgdlp := (supported_energyDomain t g hg).2
  have hb := supported_endpoints_zero t g hg
  have hip := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := -t) (b := t) (u := fun x => star (φ x)) (v := g)
    (u' := fun x => star (iteratedDeriv 1 φ x)) (v' := iteratedDeriv 1 g)
    hφ.continuous.star.continuousOn hg.1.1.continuous.continuousOn
    (fun x _ => by simpa [iteratedDeriv_one] using
      (hφ.differentiable (by norm_num) x).hasDerivAt.star)
    (fun x _ => by simpa [iteratedDeriv_one] using
      (hg.1.1.differentiable (by simp) x).hasDerivAt)
    (hφd.star.intervalIntegrable _ _) (hgd.intervalIntegrable _ _)
  simp only [hb.1, hb.2, mul_zero, sub_zero] at hip
  have hi1 : Integrable (fun x => star (φ x) * iteratedDeriv 1 g x)
      (windowMeasure t) := (hφ.continuous.star.mul hgd).integrableOn_Icc
  have hi2 : Integrable (fun x => star (iteratedDeriv 1 φ x) * g x)
      (windowMeasure t) := (hφd.star.mul hg.1.1.continuous).integrableOn_Icc
  have hsum : (∫ x, star (φ x) * iteratedDeriv 1 g x +
      star (iteratedDeriv 1 φ x) * g x ∂windowMeasure t) = 0 := by
    unfold windowMeasure
    rw [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by linarith : -t ≤ t)]
    convert hip using 1
    congr 1
    ext x
    ring
  have hinner : ⟪derivativeProbe t φ, energyVector t g⟫_ℂ =
      ⟪windowL2 t φ, windowL2 t (iteratedDeriv 1 g)⟫_ℂ +
      ⟪windowL2 t (iteratedDeriv 1 φ), windowL2 t g⟫_ℂ := by
    simp [derivativeProbe, energyVector, PiLp.inner_apply, Fin.sum_univ_two,
      inner_smul_left, inner_smul_right, map_ofNat]
  rw [hinner, windowL2_inner t φ _ hφlp hgdlp,
    windowL2_inner t _ g hφdlp hglp, ← integral_add hi1 hi2]
  exact hsum

/-- Integration by parts is a closed linear constraint, so it survives the
span and completion in the exact published energySubspace definition. -/
theorem derivativeProbe_inner_physical (t : ℝ) (ht : 0 < t)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) (h : Physical t) :
    ⟪derivativeProbe t φ, (h : Ambient t)⟫_ℂ = 0 := by
  let K : Submodule ℂ (Ambient t) := (ℂ ∙ derivativeProbe t φ)ᗮ
  have hs : energySubspace t ≤ K := by
    unfold energySubspace
    apply Submodule.topologicalClosure_minimal _ _
      (ℂ ∙ derivativeProbe t φ).isClosed_orthogonal
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
      (derivativeProbe_inner_energy t ht φ g hφ hg)
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hs h.2)

/-- RG-1a closed on the prescribed carrier. Smooth probes are used only to
test the first coordinate; the physical carrier is never replaced. -/
theorem energyGraph_no_derivative_only (t : ℝ) (ht : 0 < t) :
    ∀ h : Physical t, (h : Ambient t) 1 = 0 → h = 0 := by
  intro h hh
  have hfirst : (h : Ambient t) 0 = 0 := by
    apply (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := windowMeasure t)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).eq_zero_of_inner_right ℂ
    intro φ
    have hip := derivativeProbe_inner_physical t ht φ (φ.smooth 1) h
    have hlp : windowL2 t φ = φ.toLp 2 (windowMeasure t) := by
      simp only [windowL2, dif_pos (φ.memLp 2 (windowMeasure t)), SchwartzMap.toLp]
    simpa [derivativeProbe, PiLp.inner_apply, Fin.sum_univ_two, hh, hlp] using hip
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [hfirst, hh]

end ConnesGreen

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

theorem windowL2_L (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    windowL2 t (problemOneL g) = -windowL2 t (iteratedDeriv 2 g) +
      (1 / 4 : ℂ) • windowL2 t g := by
  have hf := continuous_window_memLp t _
    (hg.1.1.continuous_iteratedDeriv 2 (by norm_cast <;> simp))
  have hh := (supported_energyDomain t g hg).1
  change windowL2 t (-iteratedDeriv 2 g + (1 / 4 : ℂ) • g) = _
  simp only [windowL2, dif_pos hf, dif_pos hh,
    dif_pos (hf.neg.add (hh.const_smul (1 / 4 : ℂ))),
    MemLp.toLp_add, MemLp.toLp_neg, MemLp.toLp_const_smul]
  rfl

theorem sourceLoad_L_sub_energy_orthogonal (t : ℝ) (ht : 0 < t)
    (g : ℝ → ℂ) (hg : SupportedTest t g) :
    sourceLoad t (windowL2 t (problemOneL g)) - energyVector t g ∈ (energySubspace t)ᗮ := by
  let D := sourceLoad t (windowL2 t (problemOneL g)) - energyVector t g
  have hi : ∀ u : ℝ → ℂ, SupportedTest t u → ⟪energyVector t u, D⟫_ℂ = 0 := by
    intro u hu
    have hder : ContDiff ℝ 1 (iteratedDeriv 1 g) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1)).mp
        (hg.1.1.of_le (by norm_cast <;> simp)) |>.2
    have hip := derivativeProbe_inner_energy t ht (iteratedDeriv 1 g) u hder hu
    have hid : iteratedDeriv 1 (iteratedDeriv 1 g) = iteratedDeriv 2 g := by
      simp [iteratedDeriv_succ, iteratedDeriv_one]
    have hip' : ⟪windowL2 t (iteratedDeriv 1 g), windowL2 t (iteratedDeriv 1 u)⟫_ℂ +
        ⟪windowL2 t (iteratedDeriv 2 g), windowL2 t u⟫_ℂ = 0 := by
      simpa [derivativeProbe, energyVector, PiLp.inner_apply, Fin.sum_univ_two,
        inner_smul_left, inner_smul_right, map_ofNat,
        iteratedDeriv_succ, iteratedDeriv_one] using hip
    have hc := congrArg (starRingEnd ℂ) hip'
    simp only [map_add, map_zero, inner_conj_symm] at hc
    have hex : ⟪energyVector t u, D⟫_ℂ =
        -(⟪windowL2 t (iteratedDeriv 1 u), windowL2 t (iteratedDeriv 1 g)⟫_ℂ +
          ⟪windowL2 t u, windowL2 t (iteratedDeriv 2 g)⟫_ℂ) := by
      simp [D, sourceLoad, energyVector, PiLp.inner_apply, Fin.sum_univ_two,
        inner_sub_right, windowL2_L t g hg, inner_add_right, inner_neg_right,
        inner_smul_left, inner_smul_right, map_ofNat]
      ring
    rw [hex, hc, neg_zero]
  have hs : energySubspace t ≤ (ℂ ∙ D)ᗮ := by
    unfold energySubspace
    apply Submodule.topologicalClosure_minimal _ _ (ℂ ∙ D).isClosed_orthogonal
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    exact hi u hu
  apply (energySubspace t).mem_orthogonal D |>.mpr
  intro u hu
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hu)

/-- The computed source embedding of Lg is exactly the original energy image
of g, in the same completed physical carrier. -/
theorem sourceEmbed_L (t : ℝ) (ht : 0 < t) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    sourceEmbed t (problemOneL g) =
      (⟨energyVector t g, supported_energy_mem t g hg⟩ : Physical t) := by
  let e : Physical t := ⟨energyVector t g, supported_energy_mem t g hg⟩
  have hz := (energySubspace t).orthogonalProjectionOnto_eq_zero_iff.mpr
    (sourceLoad_L_sub_energy_orthogonal t ht g hg)
  change (energySubspace t).orthogonalProjectionOnto
    (sourceLoad t (windowL2 t (problemOneL g)) - (e : Ambient t)) = 0 at hz
  rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hz
  exact sub_eq_zero.mp hz

theorem source_pairing_eq_original_integral (t : ℝ) (ht : 0 < t)
    (g : ℝ → ℂ) (hg : SupportedTest t g) (ρ : CriticalZeros) :
    ⟪sourceEmbed t (actualGreenSource ρ), sourceEmbed t (problemOneL g)⟫_ℂ =
      ∫ x in -t..t, star (greenColumn t ρ x) * problemOneL g x := by
  rw [sourceEmbed_L t ht g hg]
  change ⟪sourceLift t (windowL2 t (actualGreenSource ρ)),
    (⟨energyVector t g, supported_energy_mem t g hg⟩ : Physical t)⟫_ℂ = _
  rw [sourceLift_inner]
  have he : (energyVector t g) 1 = (1 / 2 : ℂ) • windowL2 t g := by
    simp [energyVector]
  rw [he, inner_smul_right]
  have hm : (2 : ℂ) * ((1 / 2 : ℂ) *
      ⟪windowL2 t (actualGreenSource ρ), windowL2 t g⟫_ℂ) =
      ⟪windowL2 t (actualGreenSource ρ), windowL2 t g⟫_ℂ := by ring
  rw [hm, windowL2_inner t _ _ (actual_source_memLp t ρ)
    (supported_energyDomain t g hg).1]
  unfold windowMeasure
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -t ≤ t)]
  have hd : problemOneGreenDenom (actualGreenOrdinate ρ) ≠ 0 :=
    reflected_ordinate_denominator_ne_zero ρ.1 ρ.2
  rw [greenColumn, dirichlet_source_pairing_eq_analysis t ht _ g hg.1,
    dirichletTestAnalysis_eq_source t ht (actualGreenOrdinate ρ) hd g hg]
  rfl

/-- RG-3 closed independently of the remaining RG-2 column membership and
metric theorem. The source representative is exactly Lg. -/
theorem supported_source_pairing (t : ℝ) (ht : 0 < t) : TestPairing t := by
  intro g hg
  exact ⟨supported_energyDomain t g hg, supported_L_memLp t g hg,
    fun ρ => ⟨supported_Green_product_integrable t g hg ρ,
      source_pairing_eq_original_integral t ht g hg ρ⟩⟩

end ConnesGreen

namespace ConnesGreen
open Filter WeilDefect WeilDefect.ConnesNative
theorem windowL2_norm_sq (t : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    ‖windowL2 t f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂windowMeasure t := by
  rw [@norm_sq_eq_re_inner ℂ]
  change (⟪windowL2 t f, windowL2 t f⟫_ℂ).re = _
  rw [windowL2_inner t f f (continuous_window_memLp t f hf) (continuous_window_memLp t f hf)]
  have he : (∫ x, star (f x) * f x ∂windowMeasure t) =
      ((∫ x, ‖f x‖ ^ 2 ∂windowMeasure t : ℝ) : ℂ) := by
    trans ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂windowMeasure t
    · apply integral_congr_ae
      exact Eventually.of_forall (fun x => by simpa [RCLike.star_def] using Complex.conj_mul' (f x))
    · exact integral_complex_ofReal
  rw [he]
  rfl

def physicalTestEnergy (g : ℝ → ℂ) : ℝ :=
  (∫ x : ℝ, ‖iteratedDeriv 1 g x‖ ^ 2) + (1 / 4 : ℝ) * (∫ x : ℝ, ‖g x‖ ^ 2)

theorem physicalTestEnergy_nonnegative (g : ℝ → ℂ) : 0 ≤ physicalTestEnergy g := by
  unfold physicalTestEnergy
  exact add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _)))

/-- The physical source norm is exactly the original test's global Dirichlet
energy. In particular it is independent of any window containing its support. -/
theorem sourceEmbed_L_norm_sq_exact (t : ℝ) (ht : 0 < t)
    (g : ℝ → ℂ) (hg : SupportedTest t g) :
    ‖sourceEmbed t (problemOneL g)‖ ^ 2 = physicalTestEnergy g := by
  rw [sourceEmbed_L t ht g hg]
  change ‖energyVector t g‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖windowL2 t (iteratedDeriv 1 g)‖ ^ 2 +
    ‖(1 / 2 : ℂ) • windowL2 t g‖ ^ 2 = _
  have hc : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
  rw [norm_smul, mul_pow, hc,
    windowL2_norm_sq t (iteratedDeriv 1 g) (hg.1.1.continuous_iteratedDeriv 1 (by simp)),
    windowL2_norm_sq t g hg.1.1.continuous]
  have hs : tsupport g ⊆ Set.Icc (-t) t :=
    hg.2.trans Set.Ioo_subset_Icc_self
  have hd : tsupport (iteratedDeriv 1 g) ⊆ tsupport g := by
    rw [iteratedDeriv_one]
    exact tsupport_deriv_subset
  have hi : (∫ x, ‖g x‖ ^ 2 ∂windowMeasure t) = ∫ x : ℝ, ‖g x‖ ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    simp [h0]
  have hid : (∫ x, ‖iteratedDeriv 1 g x‖ ^ 2 ∂windowMeasure t) =
      ∫ x : ℝ, ‖iteratedDeriv 1 g x‖ ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs (hd h)))
    simp [h0]
  rw [hi, hid]
  rfl

end ConnesGreen


namespace ConnesGreen
open WeilDefect.ConnesNative
theorem supportedTest_mono {t T : ℝ} {g : ℝ → ℂ}
    (hg : SupportedTest t g) (htT : t ≤ T) : SupportedTest T g := by
  refine ⟨hg.1, ?_⟩
  intro x hx
  obtain ⟨hl, hr⟩ := hg.2 hx
  constructor <;> linarith

end ConnesGreen
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

/-- Original window inner product becomes a global integral when its LEFT
function is supported in that window. -/
theorem windowL2_inner_global_of_support (t : ℝ) (f h : ℝ → ℂ)
    (hf : Continuous f) (hh : Continuous h) (hs : tsupport f ⊆ Icc (-t) t) :
    ⟪windowL2 t f, windowL2 t h⟫_ℂ = ∫ x : ℝ, star (f x) * h x := by
  rw [windowL2_inner t f h (continuous_window_memLp t f hf)
    (continuous_window_memLp t h hh)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  simp [h0]

/-- Exact original Gram custody for a pair of supported test vectors across
nested windows. No carrier identification is assumed. -/
theorem source_test_inner_window_independent (t T : ℝ) (ht : 0 < t) (hT : 0 < T)
    (htT : t ≤ T) (g h : ℝ → ℂ) (hg : SupportedTest t g) (hh : SupportedTest t h) :
    ⟪sourceEmbed t (problemOneL g), sourceEmbed t (problemOneL h)⟫_ℂ =
      ⟪sourceEmbed T (problemOneL g), sourceEmbed T (problemOneL h)⟫_ℂ := by
  have hgT := supportedTest_mono hg htT
  have hhT := supportedTest_mono hh htT
  rw [sourceEmbed_L t ht g hg, sourceEmbed_L t ht h hh,
    sourceEmbed_L T hT g hgT, sourceEmbed_L T hT h hhT]
  change ⟪energyVector t g, energyVector t h⟫_ℂ = ⟪energyVector T g, energyVector T h⟫_ℂ
  simp [energyVector, PiLp.inner_apply, Fin.sum_univ_two, inner_smul_left, inner_smul_right, -iteratedDeriv_one]
  have hs : tsupport g ⊆ Icc (-t) t := hg.2.trans Ioo_subset_Icc_self
  have hsT : tsupport g ⊆ Icc (-T) T := hgT.2.trans Ioo_subset_Icc_self
  have hd : tsupport (iteratedDeriv 1 g) ⊆ tsupport g := by
    rw [iteratedDeriv_one]; exact tsupport_deriv_subset
  rw [windowL2_inner_global_of_support t g h hg.1.1.continuous hh.1.1.continuous hs,
    windowL2_inner_global_of_support T g h hgT.1.1.continuous hhT.1.1.continuous hsT,
    windowL2_inner_global_of_support t (iteratedDeriv 1 g) (iteratedDeriv 1 h)
      (hg.1.1.continuous_iteratedDeriv 1 (by simp)) (hh.1.1.continuous_iteratedDeriv 1 (by simp)) (hd.trans hs),
    windowL2_inner_global_of_support T (iteratedDeriv 1 g) (iteratedDeriv 1 h)
      (hgT.1.1.continuous_iteratedDeriv 1 (by simp)) (hhT.1.1.continuous_iteratedDeriv 1 (by simp)) (hd.trans hsT)]

/-- Original supported-test source family used to generate the physical space. -/
def testVectorFamily (t : ℝ) : {g : ℝ → ℂ // SupportedTest t g} → Physical t :=
  fun g => sourceEmbed t (problemOneL g.1)

theorem testVectorFamily_linearCombination_dense (t : ℝ) (ht : 0 < t) :
    DenseRange (Finsupp.linearCombination ℂ (testVectorFamily t)) := by
  let R := LinearMap.range (Finsupp.linearCombination ℂ (testVectorFamily t))
  have hr : DenseRange (Finsupp.linearCombination ℂ (testVectorFamily t)) ↔
      R.topologicalClosure = ⊤ := by
    change Dense (Set.range (Finsupp.linearCombination ℂ (testVectorFamily t))) ↔ _
    rw [dense_iff_closure_eq]
    change closure (↑R : Set (Physical t)) = Set.univ ↔ _
    rw [← Submodule.topologicalClosure_coe]
    exact SetLike.coe_set_eq (p := R.topologicalClosure) (q := ⊤)
  rw [hr, Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro v hv
  have hgen : ∀ g : {g : ℝ → ℂ // SupportedTest t g},
      ⟪energyVector t g.1, (v : Ambient t)⟫_ℂ = 0 := by
    intro g
    have hm : testVectorFamily t g ∈ LinearMap.range (Finsupp.linearCombination ℂ (testVectorFamily t)) :=
      ⟨Finsupp.single g 1, by simp⟩
    have hz := (R.mem_orthogonal v).mp hv _ hm
    simpa [testVectorFamily, sourceEmbed_L t ht g.1 g.2] using hz
  have hs : energySubspace t ≤ (ℂ ∙ (v : Ambient t))ᗮ := by
    unfold energySubspace
    apply Submodule.topologicalClosure_minimal _ _ (ℂ ∙ (v : Ambient t)).isClosed_orthogonal
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hgen g)
  have hz := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs v.2)
  apply Subtype.ext
  exact inner_self_eq_zero.mp hz

end ConnesGreen

namespace WeilDefect.MarkerStability
variable {H K ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Gram-preserving generator custody extends uniquely to an isometric
inclusion of the ORIGINAL completed domain, using its dense test family. -/
theorem exists_isometry_of_dense_gram (u : ι → H) (v : ι → K)
    (hd : DenseRange (Finsupp.linearCombination ℂ u))
    (hgram : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ) :
    ∃ U : H →ₗᵢ[ℂ] K, ∀ i, U (u i) = v i := by
  let e := Finsupp.linearCombination ℂ u
  let f := Finsupp.linearCombination ℂ v
  have hn : ∀ a : ι →₀ ℂ, ‖f a‖ = ‖e a‖ := by
    intro a
    have hi : ⟪e a, e a⟫_ℂ = ⟪f a, f a⟫_ℂ := by
      simp only [e, f, Finsupp.linearCombination_apply, Finsupp.sum,
        inner_sum, sum_inner, inner_smul_left, inner_smul_right, hgram]
    have he : ‖e a‖ ^ 2 = ‖f a‖ ^ 2 := by
      rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, hi]
    nlinarith [norm_nonneg (e a), norm_nonneg (f a)]
  let U : H →ₗᵢ[ℂ] K :=
    { toLinearMap := (f.extendOfNorm e).toLinearMap
      norm_map' := by
        refine hd.induction ?_ (isClosed_eq (by fun_prop) continuous_norm)
        rintro x ⟨y, rfl⟩
        norm_cast
        rw [LinearMap.extendOfNorm_eq hd (by use 1; simp [hn, e]), hn y] }
  refine ⟨U, ?_⟩
  intro i
  have h := LinearMap.extendOfNorm_eq (f := f) hd ⟨1, fun x => by simp [hn x, e]⟩ (Finsupp.single i 1)
  simpa [e, f, U] using h

theorem inner_ext_of_dense_generators (u : ι → H)
    (hd : DenseRange (Finsupp.linearCombination ℂ u)) (x y : H)
    (hi : ∀ i, ⟪x, u i⟫_ℂ = ⟪y, u i⟫_ℂ) : x = y := by
  apply ext_inner_right ℂ
  intro z
  refine hd.induction_on (p := fun w => ⟪x, w⟫_ℂ = ⟪y, w⟫_ℂ) z ?_ ?_
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)
  · intro a
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum,
      inner_smul_right, hi]

end WeilDefect.MarkerStability

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

theorem exists_original_window_inclusion_aux (t T : ℝ) (ht : 0 < t) (hT : 0 < T) (htT : t ≤ T) :
    ∃ U : Physical t →ₗᵢ[ℂ] Physical T,
      ∀ g : ℝ → ℂ, ∀ hg : SupportedTest t g,
        U (sourceEmbed t (problemOneL g)) = sourceEmbed T (problemOneL g) := by
  obtain ⟨U, hU⟩ := WeilDefect.MarkerStability.exists_isometry_of_dense_gram (testVectorFamily t)
    (fun g : {g : ℝ → ℂ // SupportedTest t g} => sourceEmbed T (problemOneL g.1))
    (testVectorFamily_linearCombination_dense t ht)
    (fun g h => source_test_inner_window_independent t T ht hT htT g.1 h.1 g.2 h.2)
  exact ⟨U, fun g hg => hU ⟨g, hg⟩⟩


end ConnesGreen
open ConnesGreen WeilDefect WeilDefect.ConnesNative
theorem solution (t T : ℝ) (ht : 0 < t) (hT : 0 < T) (htT : t ≤ T) :
    ∃ U : Physical t →ₗᵢ[ℂ] Physical T,
      ∀ g : ℝ → ℂ, ∀ hg : SupportedTest t g,
        U (sourceEmbed t (problemOneL g)) = sourceEmbed T (problemOneL g) := exists_original_window_inclusion_aux t T ht hT htT
