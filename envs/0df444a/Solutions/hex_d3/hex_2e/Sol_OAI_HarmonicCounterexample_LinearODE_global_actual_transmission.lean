-- Prove2me | solution 1 for OAI.HarmonicCounterexample.LinearODE.global_actual_transmission
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T01:55:13.363479+00:00
-- url     : https://prove2.me/submissions/53f0c097-2782-4cb1-aacf-07c92a9b7edd

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Definitions.hex_78.hex_9a.Def_OAIQ534HG008
import Theorems.hex_36.hex_f5.Thm_OAI_HarmonicCounterexample_FiniteControl_slProduct_has_finite_word
import Theorems.hex_2c.hex_ac.Thm_OAI_HarmonicCounterexample_LinearODE_compact_inserted_linear_C1

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Flow
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma term_continuous {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (x : E) (n : ℕ) :
    Continuous (term A x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := hA.clm_apply ih
    apply continuous_iff_continuousAt.2
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

lemma term_succ_hasDerivAt {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (x : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (term A x (n+1)) (A t (term A x n t)) t := by
  have hc := hA.clm_apply (term_continuous hA x n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma term_bound {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (n : ℕ) (t : ℝ) :
    ‖term A x n t‖ ≤ ‖x‖ * M^n * |t|^n / (n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    have hc := hA.clm_apply (term_continuous hA x n)
    have hcf (s : ℝ) : ‖A s (term A x n s)‖ ≤
        (‖x‖*M^(n+1)/(n.factorial:ℝ)) * |s|^n := by
      calc
        _ ≤ ‖A s‖ * ‖term A x n s‖ := (A s).le_opNorm _
        _ ≤ M * (‖x‖*M^n*|s|^n/(n.factorial:ℝ)) :=
          mul_le_mul (hb s) (ih s) (norm_nonneg _) hM
        _ = _ := by rw [pow_succ]; ring
    change ‖∫ s in (0:ℝ)..t, A s (term A x n s)‖ ≤ _
    calc
      _ ≤ ∫ s in Set.uIoc 0 t, ‖A s (term A x n s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Set.uIoc 0 t,
          (‖x‖*M^(n+1)/(n.factorial:ℝ)) * |s|^n := by
        apply integral_mono_ae
        · exact (hc.intervalIntegrable 0 t).def'.norm
        · exact ((continuous_const.mul (continuous_abs.pow n)).intervalIntegrable 0 t).def'
        · exact Filter.Eventually.of_forall hcf
      _ = ‖x‖ * M^(n+1) * |t|^(n+1) / ((n+1).factorial:ℝ) := by
        rw [integral_const_mul]
        have hi := integral_pow_abs_sub_uIoc (a := (0:ℝ)) (b := t) (n := n)
        simp only [sub_zero] at hi
        rw [hi, Nat.factorial_succ]
        push_cast
        field_simp



lemma term_summable {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (t : ℝ) :
    Summable (fun n => term A x n t) := by
  have hs := (Real.summable_pow_div_factorial (M*|t|)).mul_left ‖x‖
  apply hs.of_norm_bounded
  intro n
  simpa only [mul_pow, mul_div_assoc, mul_assoc] using term_bound hA hM hb x n t

lemma flow_eq {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (t : ℝ) :
    flow A x t = x + ∑' n, term A x (n+1) t := by
  exact (term_summable hA hM hb x t).tsum_eq_zero_add

omit [CompleteSpace E] in
lemma term_zero (A : ℝ → E →L[ℝ] E) (x : E) :
    ∀ n, term A x (n+1) 0 = 0 := by intros; simp [term]

omit [CompleteSpace E] in
lemma flow_initial (A : ℝ → E →L[ℝ] E) (x : E) : flow A x 0 = x := by
  unfold flow
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => contradiction
    | succ n => exact term_zero A x n

/-- A global actual solution, before any positivity, transmission or growth estimates. -/
theorem flow_hasDerivAt {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (t : ℝ) :
    HasDerivAt (flow A x) (A t (flow A x t)) t := by
  let R : ℝ := |t|+1
  have hR : 0 < R := by dsimp [R] <;> positivity
  have hu : Summable (fun n => (‖x‖*M)*(M*R)^n/(n.factorial:ℝ)) := by
    simpa only [mul_div_assoc] using
      (Real.summable_pow_div_factorial (M*R)).mul_left (‖x‖*M)
  have hbound (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-R) R) :
      ‖A y (term A x n y)‖ ≤ (‖x‖*M)*(M*R)^n/(n.factorial:ℝ) := by
    have hay : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2.le⟩
    calc
      _ ≤ ‖A y‖ * ‖term A x n y‖ := (A y).le_opNorm _
      _ ≤ M * (‖x‖*M^n*|y|^n/(n.factorial:ℝ)) :=
        mul_le_mul (hb y) (term_bound hA hM hb x n y) (norm_nonneg _) hM
      _ ≤ M * (‖x‖*M^n*R^n/(n.factorial:ℝ)) := by
        gcongr
      _ = _ := by rw [mul_pow]; ring
  have hzero : Summable (fun n => term A x (n+1) 0) := by simp only [term_zero]; exact summable_zero
  have ht : t ∈ Set.Ioo (-R) R := by
    dsimp [R]
    constructor <;> linarith [le_abs_self t, neg_abs_le t]
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => term_succ_hasDerivAt hA x n y) hbound
    (show (0:ℝ) ∈ Set.Ioo (-R) R by constructor <;> linarith) hzero ht
  have hmap := (A t).map_tsum (term_summable hA hM hb x t)
  change A t (flow A x t) = _ at hmap
  rw [← hmap] at hd
  have he : flow A x = fun y => x + ∑' n, term A x (n+1) y :=
    funext (flow_eq hA hM hb x)
  have hh := hd.const_add x
  rw [← he] at hh
  exact hh


omit [CompleteSpace E] in
lemma solution_unique {A : ℝ → E →L[ℝ] E} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) {f g : ℝ → E} {t₀ : ℝ}
    (hf : ∀ t, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t, HasDerivAt g (A t (g t)) t) (he : f t₀ = g t₀) : f = g := by
  apply ODE_solution_unique_univ (s := fun _ => Set.univ) (K := ⟨M,hM⟩)
    (fun t => ((A t).lipschitz.weaken (hb t)).lipschitzOnWith)
    (fun t => ⟨hf t, Set.mem_univ _⟩) (fun t => ⟨hg t, Set.mem_univ _⟩) he

lemma flow_add {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x y : E) (t : ℝ) :
    flow A (x+y) t = flow A x t + flow A y t := by
  have hd (s : ℝ) : HasDerivAt (fun s => flow A x s + flow A y s)
      (A s (flow A x s + flow A y s)) s := by
    simpa only [map_add, Pi.add_def] using (flow_hasDerivAt hA hM hb x s).add
      (flow_hasDerivAt hA hM hb y s)
  have hh := solution_unique hM hb (flow_hasDerivAt hA hM hb (x+y)) hd
    (t₀ := 0) (by simp only [flow_initial])
  exact congrFun hh t

lemma flow_smul {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (c : ℝ) (x : E) (t : ℝ) :
    flow A (c • x) t = c • flow A x t := by
  have hd (s : ℝ) : HasDerivAt (fun s => c • flow A x s)
      (A s (c • flow A x s)) s := by
    simpa only [map_smul, Pi.smul_def] using (flow_hasDerivAt hA hM hb x s).const_smul c
  have hh := solution_unique hM hb (flow_hasDerivAt hA hM hb (c • x)) hd
    (t₀ := 0) (by simp only [flow_initial])
  exact congrFun hh t

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma block_apply (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (t : ℝ) (v : E×E) :
    block A b t v = (v.2, A t v.1 - b t • v.2) := rfl

lemma block_eq (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (t : ℝ) :
    block A b t = (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E) +
      (ContinuousLinearMap.inr ℝ E E).comp
        ((A t).comp (ContinuousLinearMap.fst ℝ E E) - b t • ContinuousLinearMap.snd ℝ E E) := by
  ext v <;> simp [block]

lemma block_continuous {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) : Continuous (block A b) := by
  simp only [funext (block_eq A b)]
  exact continuous_const.add (continuous_const.clm_comp
    ((hA.clm_comp continuous_const).sub (hb.smul continuous_const)))

lemma block_bound {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hA : ∀ t, ‖A t‖ ≤ MA) (hb : ∀ t, |b t| ≤ Mb) (t : ℝ) :
    ‖block A b t‖ ≤ 1+MA+Mb := by
  rw [block, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  apply max_le
  · exact (ContinuousLinearMap.norm_snd_le ℝ E E).trans (by linarith)
  · calc
      _ ≤ ‖(A t).comp (ContinuousLinearMap.fst ℝ E E)‖ +
            ‖b t • ContinuousLinearMap.snd ℝ E E‖ := norm_sub_le _ _
      _ ≤ ‖A t‖ * ‖ContinuousLinearMap.fst ℝ E E‖ +
            |b t| * ‖ContinuousLinearMap.snd ℝ E E‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (ContinuousLinearMap.opNorm_comp_le (A t) (ContinuousLinearMap.fst ℝ E E)) le_rfl
      _ ≤ MA*1+Mb*1 := by
        exact add_le_add
          (mul_le_mul (hA t) (ContinuousLinearMap.norm_fst_le ℝ E E) (norm_nonneg _) hMA)
          (mul_le_mul (hb t) (ContinuousLinearMap.norm_snd_le ℝ E E) (norm_nonneg _) hMb)
      _ ≤ _ := by linarith

lemma value_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) :
    value A b l x 0 = x := by simp [value, phase, flow_initial]

lemma velocity_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) :
    velocity A b l x 0 = l • x := by simp [velocity, phase, flow_initial]

variable [CompleteSpace E]

lemma value_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (value A b l x) (velocity A b l x t) t := by
  have hd := flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
    (block_bound hMA hMb hAn hbn) (x,l • x) t
  exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd

lemma velocity_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (velocity A b l x)
      (A t (value A b l x t) - b t • velocity A b l x t) t := by
  have hd := flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
    (block_bound hMA hMb hAn hbn) (x,l • x) t
  exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact matching to the regular Euclidean solution on the entire negative
logarithmic half-line, obtained by uniqueness rather than an asymptotic ansatz. -/
theorem phase_euclidean_tail {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    {l B : ℝ} (hAi : ∀ t ≤ 0, ∀ v, A t v = (l*(l+B)) • v)
    (hbi : ∀ t ≤ 0, b t = B) (x : E) {t : ℝ} (ht : t ≤ 0) :
    phase A b l x t = Real.exp (l*t) • (x,l • x) := by
  let f : ℝ → E×E := fun s => Real.exp (l*s) • (x,l • x)
  have hd (s : ℝ) : HasDerivAt (phase A b l x)
      (block A b s (phase A b l x s)) s :=
    flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
      (block_bound hMA hMb hAn hbn) (x,l • x) s
  have hf (s : ℝ) : HasDerivAt f ((Real.exp (l*s)*l) • (x,l • x)) s := by
    change HasDerivAt (fun s => Real.exp (l*s) • (x,l • x)) _ s
    convert (((hasDerivAt_id s).const_mul l).exp).smul_const (x,l • x) using 1 <;> first | rfl | simp only [id_eq, mul_one]
  have hfode (s : ℝ) (hs : s ≤ 0) : HasDerivAt f (block A b s (f s)) s := by
    convert hf s using 1
    all_goals try with_reducible_and_instances rfl
    rw [block_apply]
    dsimp only [f, Prod.smul_fst, Prod.smul_snd]
    rw [hAi s hs, hbi s hs]
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_smul]
    · simp only [Prod.smul_snd, smul_smul]
      module
  have hunique := ODE_solution_unique_of_mem_Icc_left
    (s := fun _ => Set.univ) (K := ⟨1+MA+Mb, by positivity⟩)
    (a := t) (b := 0)
    (fun s _ => ((block A b s).lipschitz.weaken (block_bound hMA hMb hAn hbn s)).lipschitzOnWith)
    (continuous_iff_continuousAt.2 (fun s => (hd s).continuousAt)).continuousOn
    (fun s _ => (hd s).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (continuous_iff_continuousAt.2 (fun s => (hf s).continuousAt)).continuousOn
    (fun s hs => (hfode s hs.2).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (show phase A b l x 0 = f 0 by simp [phase, f, flow_initial])
  exact hunique ⟨le_rfl,ht⟩

lemma value_euclidean_tail {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    {l B : ℝ} (hAi : ∀ t ≤ 0, ∀ v, A t v = (l*(l+B)) • v)
    (hbi : ∀ t ≤ 0, b t = B) (x : E) {t : ℝ} (ht : t ≤ 0) :
    value A b l x t = Real.exp (l*t) • x := by
  exact congrArg Prod.fst (phase_euclidean_tail hA hb hMA hMb hAn hbn hAi hbi x ht)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE

lemma integratingWeight_pos (b : ℝ → ℝ) (t : ℝ) : 0 < integratingWeight b t :=
  Real.exp_pos _

lemma integratingWeight_initial (b : ℝ → ℝ) : integratingWeight b 0 = 1 := by
  simp [integratingWeight]

lemma integratingWeight_deriv {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (integratingWeight b) (integratingWeight b t*b t) t := by
  exact (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
    hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt).exp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

/-- Exact weighted energy identity; no invertibility of the value block is assumed. -/
lemma weighted_energy_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) {y z : ℝ → E} {t : ℝ}
    (hy : HasDerivAt y (z t) t)
    (hz : HasDerivAt z (A t (y t)-b t • z t) t) :
    HasDerivAt (fun t => integratingWeight b t * ⟪y t,z t⟫_ℝ)
      (integratingWeight b t*(⟪y t,A t (y t)⟫_ℝ+‖z t‖^2)) t := by
  have hd := (integratingWeight_deriv hb t).fun_mul (hy.inner ℝ hz)
  convert hd using 1 <;> first | rfl |
    (simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] <;> ring)

lemma weighted_energy_monotone {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {y z : ℝ → E}
    (hy : ∀ t, HasDerivAt y (z t) t)
    (hz : ∀ t, HasDerivAt z (A t (y t)-b t • z t) t) :
    Monotone (fun t => integratingWeight b t * ⟪y t,z t⟫_ℝ) := by
  exact monotone_of_hasDerivAt_nonneg (fun t => weighted_energy_deriv hb (hy t) (hz t))
    (fun t => mul_nonneg (integratingWeight_pos b t).le (add_nonneg (hAp t _) (sq_nonneg _)))

/-- Center-regular initial data have a strictly positive pairing for all t≥0.
This rules out conjugate zeros and produces the value-block injectivity. -/
lemma regular_pairing_positive {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {y z : ℝ → E}
    (hy : ∀ t, HasDerivAt y (z t) t)
    (hz : ∀ t, HasDerivAt z (A t (y t)-b t • z t) t)
    {l : ℝ} (hl : 0 < l) (hinit : z 0 = l • y 0) (hne : y 0 ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < ⟪y t,z t⟫_ℝ := by
  have hm := weighted_energy_monotone hb hAp hy hz ht
  dsimp only at hm
  rw [integratingWeight_initial, one_mul, hinit, inner_smul_right,
    real_inner_self_eq_norm_sq] at hm
  have hnorm : 0 < ‖y 0‖^2 := sq_pos_of_pos (norm_pos_iff.2 hne)
  exact (mul_pos_iff_of_pos_left (integratingWeight_pos b t)).1 ((mul_pos hl hnorm).trans_le hm)

variable [CompleteSpace E]

lemma value_nonzero_of_nonnegative {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l : ℝ} (hl : 0 < l)
    {x : E} (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) : value A b l x t ≠ 0 := by
  have he := regular_pairing_positive hb hAp
    (value_deriv hA hb hMA hMb hAn hbn l x)
    (velocity_deriv hA hb hMA hMb hAn hbn l x) hl
    (by simp only [value_initial, velocity_initial])
    (by simpa only [value_initial] using hx) ht
  intro hh
  rw [hh, inner_zero_left] at he
  exact lt_irrefl _ he

lemma value_linear {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ) :
    IsLinearMap ℝ (fun x => value A b l x t) := by
  refine ⟨?_, ?_⟩
  · intro x y
    change (flow (block A b) (x+y,l • (x+y)) t).1 = _
    rw [show (x+y,l • (x+y)) = (x,l • x)+(y,l • y) by simp [smul_add],
      flow_add (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
        (block_bound hMA hMb hAn hbn)]
    rfl
  · intro c x
    change (flow (block A b) (c • x,l • (c • x)) t).1 = _
    rw [show (c • x,l • (c • x)) = c • (x,l • x) by simp [smul_comm l c],
      flow_smul (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
        (block_bound hMA hMb hAn hbn)]
    rfl

lemma value_injective_of_nonnegative {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l : ℝ} (hl : 0 < l)
    {t : ℝ} (ht : 0 ≤ t) : Function.Injective (fun x => value A b l x t) := by
  let F : E →ₗ[ℝ] E := (value_linear hA hb hMA hMb hAn hbn l t).mk'
  apply F.ker_eq_bot.1
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra hne
  exact value_nonzero_of_nonnegative hA hb hMA hMb hAn hbn hAp hl hne ht hx

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

/-- Symplectic flux cancellation for two actual center-regular solutions. -/
lemma weighted_wronskian_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) {u v p q : ℝ → E} {t : ℝ}
    (hA : ∀ x y, ⟪A t x,y⟫_ℝ = ⟪x,A t y⟫_ℝ)
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v (A t (u t)-b t • v t) t)
    (hp : HasDerivAt p (q t) t) (hq : HasDerivAt q (A t (p t)-b t • q t) t) :
    HasDerivAt (fun t => integratingWeight b t*(⟪u t,q t⟫_ℝ-⟪v t,p t⟫_ℝ)) 0 t := by
  have hd := (integratingWeight_deriv hb t).fun_mul ((hu.inner ℝ hq).fun_sub (hv.inner ℝ hp))
  convert hd using 1 <;> first | rfl |
    (simp only [inner_sub_right,inner_sub_left,inner_smul_right,inner_smul_left,starRingEnd_apply,star_trivial,hA] <;> ring)

lemma weighted_wronskian_constant {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) (hA : ∀ t x y, ⟪A t x,y⟫_ℝ = ⟪x,A t y⟫_ℝ)
    {u v p q : ℝ → E}
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, HasDerivAt v (A t (u t)-b t • v t) t)
    (hp : ∀ t, HasDerivAt p (q t) t) (hq : ∀ t, HasDerivAt q (A t (p t)-b t • q t) t)
    {l : ℝ} (hvi : v 0 = l • u 0) (hqi : q 0 = l • p 0) (t : ℝ) :
    ⟪u t,q t⟫_ℝ = ⟪v t,p t⟫_ℝ := by
  have hc := is_const_of_deriv_eq_zero (fun s =>
    (weighted_wronskian_deriv hb (hA s) (hu s) (hv s) (hp s) (hq s)).differentiableAt)
    (fun s => (weighted_wronskian_deriv hb (hA s) (hu s) (hv s) (hp s) (hq s)).deriv)
  have he := hc t 0
  rw [hvi,hqi,inner_smul_right,inner_smul_left,starRingEnd_apply,star_trivial,sub_self,mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (integratingWeight_pos b t).ne')

variable [CompleteSpace E]

lemma regular_wronskian_zero {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAs : ∀ t x y, ⟪A t x,y⟫_ℝ = ⟪x,A t y⟫_ℝ)
    (l : ℝ) (x y : E) (t : ℝ) :
    ⟪value A b l x t,velocity A b l y t⟫_ℝ =
      ⟪velocity A b l x t,value A b l y t⟫_ℝ := by
  exact weighted_wronskian_constant (l := l) hb hAs
    (value_deriv hA hb hMA hMb hAn hbn l x) (velocity_deriv hA hb hMA hMb hAn hbn l x)
    (value_deriv hA hb hMA hMb hAn hbn l y) (velocity_deriv hA hb hMA hMb hAn hbn l y)
    (by simp only [velocity_initial,value_initial]) (by simp only [velocity_initial,value_initial]) t

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma leftAction_continuous {A : ℝ → E →L[ℝ] E} (hA : Continuous A) : Continuous (leftAction A) :=
  (ContinuousLinearMap.compL ℝ E E E).continuous.comp hA

lemma leftAction_norm_le (A : ℝ → E →L[ℝ] E) (t : ℝ) : ‖leftAction A t‖ ≤ ‖A t‖ := by
  apply le_trans ((ContinuousLinearMap.compL ℝ E E E).le_opNorm (A t))
  exact (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compL_le ℝ E E E) (norm_nonneg _)).trans_eq (one_mul _)

variable [CompleteSpace E]

lemma operatorValue_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ) :
    HasDerivAt (operatorValue A b l) (operatorVelocity A b l t) t :=
  value_deriv (leftAction_continuous hA) hb hMA hMb
    (fun t => (leftAction_norm_le A t).trans (hAn t)) hbn l (ContinuousLinearMap.id ℝ E) t

lemma operatorVelocity_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ) :
    HasDerivAt (operatorVelocity A b l)
      (A t * operatorValue A b l t - b t • operatorVelocity A b l t) t :=
  velocity_deriv (leftAction_continuous hA) hb hMA hMb
    (fun t => (leftAction_norm_le A t).trans (hAn t)) hbn l (ContinuousLinearMap.id ℝ E) t

lemma operatorValue_apply_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (fun s => operatorValue A b l s x) (operatorVelocity A b l s x) s := by
  simpa only [add_zero,map_zero] using
    (operatorValue_deriv hA hb hMA hMb hAn hbn l s).clm_apply (hasDerivAt_const s x)

lemma operatorVelocity_apply_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (fun s => operatorVelocity A b l s x)
      (A s (operatorValue A b l s x)-b s • operatorVelocity A b l s x) s := by
  simpa only [add_zero,map_zero,sub_apply,smul_apply,mul_apply_eq_comp] using
    (operatorVelocity_deriv hA hb hMA hMb hAn hbn l s).clm_apply (hasDerivAt_const s x)

lemma operatorPhase_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (fun s => (operatorValue A b l s x,operatorVelocity A b l s x))
      (block A b s (operatorValue A b l s x,operatorVelocity A b l s x)) s := by
  exact (operatorValue_apply_deriv hA hb hMA hMb hAn hbn l x s).prodMk
    (operatorVelocity_apply_deriv hA hb hMA hMb hAn hbn l x s)

omit [CompleteSpace E] in
lemma operatorPhase_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) :
    (operatorValue A b l 0 x,operatorVelocity A b l 0 x) = (x,l • x) := by
  simp only [operatorValue,operatorVelocity,value_initial,velocity_initial,
    ContinuousLinearMap.id_apply,smul_apply]

lemma operatorPhase_apply {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    (operatorValue A b l t x,operatorVelocity A b l t x) = phase A b l x t := by
  have hh : (fun t => (operatorValue A b l t x,operatorVelocity A b l t x)) =
      flow (block A b) (x,l • x) :=
    solution_unique (E := E×E) (A := block A b)
      (f := fun t => (operatorValue A b l t x,operatorVelocity A b l t x))
      (g := flow (block A b) (x,l • x)) (by positivity : 0 ≤ 1+MA+Mb) (block_bound hMA hMb hAn hbn)
      (operatorPhase_deriv hA hb hMA hMb hAn hbn l x)
      (flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
        (block_bound hMA hMb hAn hbn) (x,l • x))
      (t₀ := 0) (by rw [flow_initial]; exact operatorPhase_initial A b l x)
  exact congrFun hh t

lemma operatorValue_apply {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    operatorValue A b l t x = value A b l x t :=
  congrArg Prod.fst (operatorPhase_apply hA hb hMA hMb hAn hbn l x t)

lemma operatorVelocity_apply {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    operatorVelocity A b l t x = velocity A b l x t :=
  congrArg Prod.snd (operatorPhase_apply hA hb hMA hMb hAn hbn l x t)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma operatorValue_isUnit [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l : ℝ} (hl : 0 < l)
    {t : ℝ} (ht : 0 ≤ t) : IsUnit (operatorValue A b l t) := by
  have hi : Function.Injective (operatorValue A b l t) := by
    intro x y hxy
    apply value_injective_of_nonnegative hA hb hMA hMb hAn hbn hAp hl ht
    simpa only [operatorValue_apply hA hb hMA hMb hAn hbn] using hxy
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hi, LinearMap.surjective_of_injective hi⟩

omit [CompleteSpace E] in
lemma slope_value {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {l t : ℝ}
    (hV : IsUnit (operatorValue A b l t)) (x : E) :
    slope A b l t (operatorValue A b l t x) = operatorVelocity A b l t x := by
  change ((operatorVelocity A b l t * Ring.inverse (operatorValue A b l t)) *
    operatorValue A b l t) x = _
  rw [mul_assoc,Ring.inverse_mul_cancel _ hV,mul_one]

omit [CompleteSpace E] in
lemma slope_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) :
    slope A b l 0 = l • (1 : E →L[ℝ] E) := by
  simp only [slope,operatorValue,operatorVelocity,value_initial,velocity_initial]
  change (l • (1 : E →L[ℝ] E)) * Ring.inverse 1 = _
  simp

lemma slope_symmetric {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAs : ∀ t x y, ⟪A t x,y⟫_ℝ = ⟪x,A t y⟫_ℝ) (l t : ℝ)
    (hV : IsUnit (operatorValue A b l t)) : (slope A b l t).IsSymmetric := by
  intro x y
  obtain ⟨u,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hV).2 x
  obtain ⟨v,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hV).2 y
  change ⟪slope A b l t (operatorValue A b l t u),operatorValue A b l t v⟫_ℝ =
    ⟪operatorValue A b l t u,slope A b l t (operatorValue A b l t v)⟫_ℝ
  rw [slope_value hV,slope_value hV]
  simp only [operatorValue_apply hA hb hMA hMb hAn hbn,
    operatorVelocity_apply hA hb hMA hMb hAn hbn]
  exact (regular_wronskian_zero hA hb hMA hMb hAn hbn hAs l u v t).symm

lemma slope_nonnegative {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t)
    (hV : IsUnit (operatorValue A b l t)) (x : E) : 0 ≤ ⟪x,slope A b l t x⟫_ℝ := by
  obtain ⟨u,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hV).2 x
  rw [slope_value hV]
  simp only [operatorValue_apply hA hb hMA hMb hAn hbn,
    operatorVelocity_apply hA hb hMA hMb hAn hbn]
  by_cases hu : u = 0
  · subst u
    have hv := (value_linear hA hb hMA hMb hAn hbn l t).mk'.map_zero
    change value A b l 0 t = 0 at hv
    rw [hv,inner_zero_left]
  · exact (regular_pairing_positive hb hAp
      (value_deriv hA hb hMA hMb hAn hbn l u)
      (velocity_deriv hA hb hMA hMb hAn hbn l u) hl
      (by simp only [value_initial,velocity_initial])
      (by simpa only [value_initial] using hu) ht).le

lemma clm_inverse_deriv {V : ℝ → E →L[ℝ] E} {W : E →L[ℝ] E} {t : ℝ}
    (hV : IsUnit (V t)) (hD : HasDerivAt V W t) :
    HasDerivAt (fun s => Ring.inverse (V s))
      (-(Ring.inverse (V t) * W * Ring.inverse (V t))) t := by
  obtain ⟨v,hv⟩ := hV
  have hf : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (↑v⁻¹) (↑v⁻¹)) (V t) :=
    hv ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) v
  have hd := hf.comp_hasDerivAt t hD
  simpa only [Function.comp_def,neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,← hv,Ring.inverse_unit] using hd

lemma slope_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ)
    (hV : IsUnit (operatorValue A b l t)) :
    HasDerivAt (slope A b l)
      (A t - b t • slope A b l t - slope A b l t * slope A b l t) t := by
  have hd := (operatorVelocity_deriv hA hb hMA hMb hAn hbn l t).mul
    (clm_inverse_deriv hV (operatorValue_deriv hA hb hMA hMb hAn hbn l t))
  have he : (A t * operatorValue A b l t - b t • operatorVelocity A b l t) *
      Ring.inverse (operatorValue A b l t) + operatorVelocity A b l t *
      -(Ring.inverse (operatorValue A b l t) * operatorVelocity A b l t *
        Ring.inverse (operatorValue A b l t)) =
      A t - b t • slope A b l t - slope A b l t * slope A b l t := by
    rw [sub_mul,smul_mul_assoc,mul_assoc,Ring.mul_inverse_cancel _ hV,mul_one]
    simp only [slope,mul_neg,mul_assoc,sub_eq_add_neg]
  exact he ▸ hd

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Set

/-- A genuine integrating-factor comparison on the half-line. -/
lemma integrating_factor_nonnegative (p f f' : ℝ → ℝ) (hp : Continuous p)
    (hf : ∀ t,HasDerivAt f (f' t) t) (h0 : 0 ≤ f 0)
    (hineq : ∀ t,0 ≤ t → 0 ≤ f' t+p t*f t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  let Q := fun s => ∫ u in (0:ℝ)..s,p u
  have hQ (s : ℝ) : HasDerivAt Q (p s) s :=
    intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 s)
      hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
  have hd (s : ℝ) : HasDerivAt (fun u => f u*Real.exp (Q u))
      ((f' s+p s*f s)*Real.exp (Q s)) s := by
    apply ((hf s).mul (hQ s).exp).congr_deriv
    ring
  have hm : MonotoneOn (fun u => f u*Real.exp (Q u)) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 (fun s => (hd s).continuousAt)).continuousOn
      (fun s _ => (hd s).hasDerivWithinAt)
      (fun s hs => mul_nonneg (hineq s (interior_subset hs)) (Real.exp_pos _).le)
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  have hQ0 : Q 0=0 := by simp [Q]
  change f 0*Real.exp (Q 0) ≤ f t*Real.exp (Q t) at h
  rw [hQ0,Real.exp_zero,mul_one] at h
  exact nonneg_of_mul_nonneg_left (h0.trans h) (Real.exp_pos _)

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Damping
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

lemma orthogonalMatrix_apply (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) (i j : ι) :
    orthogonalMatrix b T i j=(b.repr (T (b j))) i := by
  simp only [orthogonalMatrix,LinearMap.coe_toContinuousLinearMap',orthogonalMatrixLinear,
    LinearMap.coe_mk,AddHom.coe_mk,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    ContinuousLinearMap.coe_coe,OrthonormalBasis.coe_toBasis_repr_apply]

lemma orthogonalMatrix_mulVec (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) (x : E) :
    (orthogonalMatrix b T).mulVec (fun i => b.repr x i)=fun i => b.repr (T x) i := by
  have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T.toLinearMap x
  change (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).mulVec
    (fun i => b.toBasis.repr x i)=(fun i => b.toBasis.repr (T x) i)
  exact h

/-- Quadratic positivity is transported exactly; no equivalence-of-norms
constant contaminates the damping rate. -/
lemma orthogonalMatrix_coercive (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E)
    {c : ℝ} (hT : ∀ x,c*‖x‖^2 ≤ inner ℝ x (T x)) (v : ι → ℝ) :
    c*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*orthogonalMatrix b T i j*v j := by
  let x := b.repr.symm (WithLp.toLp 2 v)
  have hx : b.repr x=WithLp.toLp 2 v := b.repr.apply_symm_apply _
  have hn : ‖x‖^2=∑ i,(v i)^2 := by
    rw [← b.repr.norm_map x,hx]
    exact EuclideanSpace.real_norm_sq_eq _
  have hinner : inner ℝ x (T x)=∑ i,∑ j,v i*orthogonalMatrix b T i j*v j := by
    have hm := orthogonalMatrix_mulVec b T x
    have hm' : b.repr (T x)=WithLp.toLp 2 ((orthogonalMatrix b T).mulVec v) := by
      apply PiLp.ext
      intro i
      simpa only [hx] using (congrFun hm i).symm
    rw [← b.repr.inner_map_map x (T x),hx,hm']
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Matrix.mulVec,
      dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simpa only [hn,hinner] using hT x

/-- Differentiation of coordinate matrices is the genuine continuous-linear
chain rule, for both time and parameter derivatives. -/
lemma orthogonalMatrix_hasDerivAt (b : OrthonormalBasis ι ℝ E)
    {f : ℝ → E →L[ℝ] E} {f' : E →L[ℝ] E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => orthogonalMatrix b (f s)) (orthogonalMatrix b f') t :=
  (orthogonalMatrix b).hasFDerivAt.comp_hasDerivAt t hf

lemma orthogonalMatrix_riccati_deriv (b : OrthonormalBasis ι ℝ E)
    {P A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ} {t : ℝ}
    (hP : HasDerivAt P (A t-p t • P t-P t*P t) t) :
    HasDerivAt (fun s => orthogonalMatrix b (P s))
      (orthogonalMatrix b (A t)-p t • orthogonalMatrix b (P t)-
        orthogonalMatrix b (P t)*orthogonalMatrix b (P t)) t := by
  simpa only [map_sub,map_smul,orthogonalMatrix_mul] using orthogonalMatrix_hasDerivAt b hP

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_deriv_of_ne_zero {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) (⟪f t,f'⟫_ℝ/‖f t‖) t := by
  have h := hf.norm_sq.sqrt (sq_pos_of_pos (norm_pos_iff.2 h0)).ne'
  simpa only [Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] using h

/-- The norm has the sharp right upper slope, including at its zeros. -/
lemma dissipative_norm_slope {f f' : ℝ → E} {r : ℝ → ℝ} {c t : ℝ}
    (hf : HasDerivAt f (f' t) t)
    (he : ⟪f t,f' t⟫_ℝ ≤ -c*‖f t‖^2+r t*‖f t‖)
    (hz : f t = 0 → ‖f' t‖ ≤ r t) :
    ∀ z, -c*‖f t‖+r t < z → ∃ᶠ s in 𝓝[>] t,
      (s-t)⁻¹*(‖f s‖-‖f t‖) < z := by
  intro z hz'
  by_cases h0 : f t = 0
  · have hh : ‖f' t‖ < z := by
      have := hz h0
      simpa only [h0,norm_zero,mul_zero,zero_add] using lt_of_le_of_lt this (by simpa [h0] using hz')
    exact hf.hasDerivWithinAt.liminf_right_slope_norm_le hh
  · have hh : ⟪f t,f' t⟫_ℝ/‖f t‖ ≤ -c*‖f t‖+r t := by
      apply (div_le_iff₀ (norm_pos_iff.2 h0)).2
      nlinarith
    simpa only [_root_.slope,smul_eq_mul,vsub_eq_sub] using
      (norm_deriv_of_ne_zero hf h0).hasDerivWithinAt.liminf_right_slope_le (hh.trans_lt hz')

/-- Uniformly forced exponential reset in a Hilbert space. The damping
constant may have either sign in the general comparison theorem. -/
theorem dissipative_gronwall {f f' : ℝ → E} {c M a b : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (he : ∀ t ∈ Icc a b, ⟪f t,f' t⟫_ℝ ≤ -c*‖f t‖^2+M*‖f t‖)
    (hz : ∀ t ∈ Icc a b,f t = 0 → ‖f' t‖ ≤ M) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ gronwallBound ‖f a‖ (-c) M (t-a) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  apply le_gronwallBound_of_liminf_deriv_right_le hfc.norm.continuousOn _ le_rfl
    (fun _ _ => le_rfl)
  intro t ht
  exact dissipative_norm_slope (r := fun _ => M) (hf t) (he t ⟨ht.1,ht.2.le⟩)
    (hz t ⟨ht.1,ht.2.le⟩)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix
variable {ι : Type*} [Fintype ι]

lemma frobenius_inner (M N : Matrix ι ι ℝ) :
    ⟪frobenius M,frobenius N⟫_ℝ = ∑ i,∑ j,M i j*N i j := by
  simp only [PiLp.inner_apply,frobenius,RCLike.inner_apply,
    conj_trivial,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

lemma frobenius_norm_sq (M : Matrix ι ι ℝ) :
    ‖frobenius M‖^2 = ∑ i,∑ j,(M i j)^2 := by
  simpa only [frobenius,Fintype.sum_prod_type]
    using EuclideanSpace.real_norm_sq_eq (frobenius M)

/-- Coercivity of both sides of the actual Sylvester damping operator.
This is the uniform positive constant used in the Riccati error equation. -/
lemma sylvester_coercive {A B : Matrix ι ι ℝ} {a b : ℝ}
    (hA : ∀ v : ι → ℝ, a*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*A i j*v j)
    (hB : ∀ v : ι → ℝ, b*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*B i j*v j)
    (X : Matrix ι ι ℝ) :
    (a+b)*‖frobenius X‖^2 ≤ ⟪frobenius X,frobenius (A*X+X*B)⟫_ℝ := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hA (fun i => X i j))
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hB (fun j => X i j))
  have e₁ : (∑ j,a*∑ i,(X i j)^2) = a*(∑ i,∑ j,(X i j)^2) := by
    rw [← Finset.mul_sum,Finset.sum_comm]
  have e₂ : (∑ i,b*∑ j,(X i j)^2) = b*(∑ i,∑ j,(X i j)^2) := by
    rw [← Finset.mul_sum]
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [frobenius_inner,frobenius_norm_sq]
  have e : (∑ i,∑ j,X i j*((A*X+X*B) i j)) =
      (∑ j,∑ i,∑ k,X i j*A i k*X k j)+
      (∑ i,∑ k,∑ j,X i k*B k j*X i j) := by
    simp only [Matrix.add_apply,Matrix.mul_apply,mul_add,Finset.mul_sum,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
  rw [e]
  nlinarith

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma frobeniusCLM_apply (X : Matrix ι ι ℝ) : frobeniusCLM X=frobenius X := rfl

lemma frobenius_norm (X : Matrix ι ι ℝ) : ‖frobenius X‖=‖X‖ := by
  rw [Matrix.frobenius_norm_def,PiLp.norm_eq_of_L2]
  simp only [frobenius,PiLp.toLp_apply,Fintype.sum_prod_type,Real.rpow_two,Real.sqrt_eq_rpow]

omit [Fintype ι] [DecidableEq ι] in
lemma frobenius_injective : Function.Injective (frobenius (ι:=ι)) := by
  intro X Y h
  ext i j
  exact congrArg (fun v : EuclideanSpace ℝ (ι×ι) => v (i,j)) h

/-- Uniform forced damping, with the exact exponentially decaying initial term. -/
theorem sylvester_gronwall {X F L R : ℝ → Matrix ι ι ℝ} {a b c d M : ℝ}
    (hX : ∀ t,HasDerivAt X (F t-(L t*X t+X t*R t)) t)
    (hF : ∀ t ∈ Set.Icc a b,‖F t‖ ≤ M)
    (hL : ∀ t ∈ Set.Icc a b,∀ v : ι → ℝ,
      c*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*L t i j*v j)
    (hR : ∀ t ∈ Set.Icc a b,∀ v : ι → ℝ,
      d*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*R t i j*v j) :
    ∀ t ∈ Set.Icc a b,‖X t‖ ≤ gronwallBound ‖X a‖ (-(c+d)) M (t-a) := by
  have hd (t : ℝ) := frobeniusCLM.hasFDerivAt.comp_hasDerivAt t (hX t)
  have he (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ⟪frobenius (X t),frobenius (F t-(L t*X t+X t*R t))⟫_ℝ ≤
        -(c+d)*‖frobenius (X t)‖^2+M*‖frobenius (X t)‖ := by
    change ⟪frobenius (X t),frobeniusCLM (F t-(L t*X t+X t*R t))⟫_ℝ ≤ _
    rw [map_sub,inner_sub_right]
    have hco := sylvester_coercive (hL t ht) (hR t ht) (X t)
    have hcs := real_inner_le_norm (frobenius (X t)) (frobenius (F t))
    rw [frobenius_norm (F t)] at hcs
    have hmul := mul_le_mul_of_nonneg_right (hF t ht) (norm_nonneg (frobenius (X t)))
    change ⟪frobenius (X t),frobenius (F t)⟫_ℝ-
      ⟪frobenius (X t),frobenius (L t*X t+X t*R t)⟫_ℝ ≤ _
    nlinarith
  have hz (t : ℝ) (ht : t ∈ Set.Icc a b) (hx : frobenius (X t)=0) :
      ‖frobenius (F t-(L t*X t+X t*R t))‖ ≤ M := by
    have hzero : X t=0 := frobenius_injective (hx.trans (frobeniusLinear.map_zero).symm)
    simpa only [hzero,mul_zero,zero_mul,add_zero,sub_zero,frobenius_norm] using hF t ht
  simpa only [Function.comp_def,frobeniusCLM_apply,frobenius_norm] using
    dissipative_gronwall hd he hz

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The difference of the ACTUAL Riccati solution and any differentiable
comparison function satisfies the two-sided damped equation. -/
lemma riccati_error_deriv {P Q : ℝ → R} {A Q' : R} {p t : ℝ}
    (hP : HasDerivAt P (A-p • P t-P t*P t) t)
    (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun s => P s-Q s)
      ((A-p • Q t-Q t*Q t-Q')-
        (((p • (1:R))+P t)*(P t-Q t)+(P t-Q t)*Q t)) t := by
  apply (hP.fun_sub hQ).congr_deriv
  simp only [add_mul,sub_mul,mul_sub,smul_mul_assoc,one_mul]
  abel

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix Set
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma quadratic_scalar_one (v : ι → ℝ) (c : ℝ) :
    (∑ i,∑ j,v i*(c • (1 : Matrix ι ι ℝ)) i j*v j)=c*∑ i,(v i)^2 := by
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
lemma quadratic_add (v : ι → ℝ) (A B : Matrix ι ι ℝ) :
    (∑ i,∑ j,v i*(A+B) i j*v j)=
      (∑ i,∑ j,v i*A i j*v j)+(∑ i,∑ j,v i*B i j*v j) := by
  simp only [Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

/-- Genuine uniform reset including its exponentially decaying history term.
Only coefficient-size and Riccati positivity bounds are required; there is no
assumed closeness of the incoming slope to the round root. -/
theorem round_reset_estimate {A P : ℝ → Matrix ι ι ℝ} {p : ℝ → ℝ}
    {a b pmin α θ M C : ℝ}
    (hγ : 0 < pmin+α+θ) (hM : 0 ≤ M)
    (hP : ∀ t,HasDerivAt P (A t-p t • P t-P t*P t) t)
    (hp : ∀ t ∈ Icc a b,pmin ≤ p t)
    (hpos : ∀ t ∈ Icc a b,∀ v : ι → ℝ,
      α*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*P t i j*v j)
    (hforce : ∀ t ∈ Icc a b,
      ‖A t-(p t*θ+θ^2) • (1 : Matrix ι ι ℝ)‖ ≤ M)
    (hinit : ‖P a-θ • (1 : Matrix ι ι ℝ)‖ ≤ C) :
    ∀ t ∈ Icc a b,
      ‖P t-θ • (1 : Matrix ι ι ℝ)‖ ≤
        C*Real.exp (-(pmin+α+θ)*(t-a))+M/(pmin+α+θ) := by
  let X := fun t => P t-θ • (1 : Matrix ι ι ℝ)
  let F := fun t => A t-(p t*θ+θ^2) • (1 : Matrix ι ι ℝ)
  have hX (t : ℝ) : HasDerivAt X
      (F t-((p t • (1 : Matrix ι ι ℝ)+P t)*X t+X t*(θ • (1 : Matrix ι ι ℝ)))) t := by
    have hd := riccati_error_deriv (hP t) (hasDerivAt_const t (θ • (1 : Matrix ι ι ℝ)))
    apply hd.congr_deriv
    dsimp only [F,X]
    simp only [smul_smul,mul_smul_comm,mul_one,sub_zero,pow_two]
    module
  have hL (t : ℝ) (ht : t ∈ Icc a b) (v : ι → ℝ) :
      (pmin+α)*(∑ i,(v i)^2) ≤
        ∑ i,∑ j,v i*(p t • (1 : Matrix ι ι ℝ)+P t) i j*v j := by
    rw [quadratic_add,quadratic_scalar_one]
    have hm := mul_le_mul_of_nonneg_right (hp t ht) (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (v i))
    linarith [hpos t ht v]
  have hR (t : ℝ) (_ : t ∈ Icc a b) (v : ι → ℝ) :
      θ*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*(θ • (1 : Matrix ι ι ℝ)) i j*v j := by
    rw [quadratic_scalar_one]
  intro t ht
  have hg := sylvester_gronwall hX hforce hL hR t ht
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hγ.ne')] at hg
  have he : M/(-(pmin+α+θ))*(Real.exp (-(pmin+α+θ)*(t-a))-1)=
      M/(pmin+α+θ)*(1-Real.exp (-(pmin+α+θ)*(t-a))) := by rw [div_neg]; ring
  dsimp only at hg
  rw [he] at hg
  have hi := mul_le_mul_of_nonneg_right hinit (Real.exp_pos (-(pmin+α+θ)*(t-a))).le
  have hnon : 0 ≤ M/(pmin+α+θ) := div_nonneg hM hγ.le
  have hexp := Real.exp_pos (-(pmin+α+θ)*(t-a))
  dsimp only [X] at hg
  nlinarith

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Variation
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped InnerProductSpace Matrix.Norms.Frobenius
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

lemma actual_value_round_core {A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p) {MA Mp : ℝ}
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,‖A t‖ ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    {l B : ℝ} (hAc : ∀ t ≤ 0,∀ x,A t x=(l*(l+B)) • x)
    (hpc : ∀ t ≤ 0,p t=B) {t : ℝ} (ht : t ≤ 0) :
    operatorValue A p l t=Real.exp (l*t) • (1 : E →L[ℝ] E) := by
  ext x
  simpa only [smul_apply,one_apply_eq_self,
    operatorValue_apply hA hp hMA hMp hAn hpn] using
    value_euclidean_tail hA hp hMA hMp hAn hpn hAc hpc x ht

/-- No hidden assumption of a globally invertible value evolution: positivity
proves invertibility forward, and the exact Euclidean tail proves it backward. -/
lemma actual_value_unit_all_time {A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p) {MA Mp : ℝ}
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,‖A t‖ ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t x,0 ≤ inner ℝ x (A t x))
    {l B : ℝ} (hl : 0 < l) (hAc : ∀ t ≤ 0,∀ x,A t x=(l*(l+B)) • x)
    (hpc : ∀ t ≤ 0,p t=B) (t : ℝ) : IsUnit (operatorValue A p l t) := by
  rcases le_total 0 t with ht | ht
  · exact operatorValue_isUnit hA hp hMA hMp hAn hpn hAp hl ht
  · rw [actual_value_round_core hA hp hMA hMp hAn hpn hAc hpc ht]
    simpa using IsUnit.smul (Units.mk0 (Real.exp (l*t)) (Real.exp_ne_zero _))
      (isUnit_one : IsUnit (1 : E →L[ℝ] E))

/-- Uniform round reset for the ACTUAL center-regular Peano--Baker solution,
expressed in genuine orthonormal coordinates. Its incoming slope bound C is
an arbitrary history-independent barrier, not an assumed reset conclusion. -/
theorem actual_round_reset (basis : OrthonormalBasis ι ℝ E)
    {A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p) {MA Mp : ℝ}
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,‖A t‖ ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t x,0 ≤ inner ℝ x (A t x))
    {l B : ℝ} (hl : 0 < l) (hAc : ∀ t ≤ 0,∀ x,A t x=(l*(l+B)) • x)
    (hpc : ∀ t ≤ 0,p t=B) {a b pmin θ M C : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < pmin+θ) (hM : 0 ≤ M)
    (hpl : ∀ t ∈ Set.Icc a b,pmin ≤ p t)
    (hforce : ∀ t ∈ Set.Icc a b,
      ‖orthogonalMatrix basis (A t)-(p t*θ+θ^2) • (1 : Matrix ι ι ℝ)‖ ≤ M)
    (hinit : ‖orthogonalMatrix basis (slope A p l a)-θ • (1 : Matrix ι ι ℝ)‖ ≤ C) :
    ∀ t ∈ Set.Icc a b,
      ‖orthogonalMatrix basis (slope A p l t)-θ • (1 : Matrix ι ι ℝ)‖ ≤
        C*Real.exp (-(pmin+θ)*(t-a))+M/(pmin+θ) := by
  have hu := actual_value_unit_all_time hA hp hMA hMp hAn hpn hAp hl hAc hpc
  have hd (t : ℝ) := orthogonalMatrix_riccati_deriv basis
    (slope_deriv hA hp hMA hMp hAn hpn l t (hu t))
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) (v : ι → ℝ) :
      (0:ℝ)*(∑ i,(v i)^2) ≤
        ∑ i,∑ j,v i*(orthogonalMatrix basis (slope A p l t)) i j*v j := by
    apply orthogonalMatrix_coercive
    intro x
    simpa only [zero_mul] using slope_nonnegative hA hp hMA hMp hAn hpn hAp hl
      (ha.trans ht.1) (hu t) x
  simpa only [add_zero] using round_reset_estimate (α := 0) (by simpa using hγ)
    hM hd hpl hpos hforce hinit

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ScalarODE
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open Set
/-- Positive scalar initial value cannot cross zero: the equation itself
makes y*y' nonnegative and y² nondecreasing. -/
lemma scalar_value_positive {A p y v : ℝ → ℝ} (hp : Continuous p)
    (hA : ∀ t,0 ≤ t → 0 ≤ A t)
    (hy : ∀ t,HasDerivAt y (v t) t)
    (hv : ∀ t,HasDerivAt v (A t*y t-p t*v t) t)
    (hy0 : 0 < y 0) (hv0 : 0 ≤ v 0) {t : ℝ} (ht : 0 ≤ t) :
    y 0 ≤ y t ∧ 0 < y t := by
  have hpair : ∀ t,0 ≤ t → 0 ≤ y t*v t := by
    intro s hs
    apply integrating_factor_nonnegative p (fun t => y t*v t)
      (fun t => v t*v t+y t*(A t*y t-p t*v t)) hp
      (fun t => (hy t).mul (hv t)) (mul_nonneg hy0.le hv0) _ hs
    intro u hu
    have h := mul_nonneg (hA u hu) (sq_nonneg (y u))
    nlinarith [sq_nonneg (v u)]
  have hd (t : ℝ) : HasDerivAt (fun s => y s^2) (2*y t*v t) t := by
    simpa using (hy t).fun_pow 2
  have hm : MonotoneOn (fun s => y s^2) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)).continuousOn
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => by have h := hpair t (interior_subset ht);nlinarith)
  have hsq (s : ℝ) (hs : 0 ≤ s) : y 0^2 ≤ y s^2 :=
    hm (by simp) hs hs
  have hpos : 0 < y t := by
    by_contra hn
    have hc : ContinuousOn y (Icc 0 t) := (continuous_iff_continuousAt.2 (fun s => (hy s).continuousAt)).continuousOn
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht hc
      (show (0:ℝ) ∈ Icc (y t) (y 0) from ⟨le_of_not_gt hn,hy0.le⟩)
    have h := hsq s hs.1
    rw [he] at h
    nlinarith
  exact ⟨by have h := hsq t ht;nlinarith,hpos⟩

lemma scalarPhase_init (A p : ℝ → ℝ) (a b : ℝ) : scalarPhase A p a b 0=(a,b) :=
  flow_initial _ _

lemma scalarPhase_deriv {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    HasDerivAt (scalarPhase A p a b)
      ((scalarPhase A p a b t).2,
        A t*(scalarPhase A p a b t).1-p t*(scalarPhase A p a b t).2) t := by
  have hAc : Continuous (fun t => ContinuousLinearMap.mul ℝ ℝ (A t)) :=
    (ContinuousLinearMap.mul ℝ ℝ).continuous.comp hA
  have hAb (t : ℝ) : ‖ContinuousLinearMap.mul ℝ ℝ (A t)‖ ≤ MA :=
    (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℝ _).trans (by simpa only [Real.norm_eq_abs] using hAn t)
  exact flow_hasDerivAt (block_continuous hAc hp) (by positivity : 0 ≤ 1+MA+Mp)
    (block_bound hMA hMp hAb hpn) (a,b) t

lemma scalarPhase_value_deriv {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    HasDerivAt (fun s => (scalarPhase A p a b s).1) (scalarPhase A p a b t).2 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (scalarPhase_deriv hA hp hMA hMp hAn hpn a b t)

lemma scalarPhase_velocity_deriv {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    HasDerivAt (fun s => (scalarPhase A p a b s).2)
      (A t*(scalarPhase A p a b t).1-p t*(scalarPhase A p a b t).2) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (scalarPhase_deriv hA hp hMA hMp hAn hpn a b t)

lemma scalarPhase_linear {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    (scalarPhase A p a b t).1=a*scalarU A p t+b*scalarV A p t := by
  have hAc : Continuous (fun t => ContinuousLinearMap.mul ℝ ℝ (A t)) :=
    (ContinuousLinearMap.mul ℝ ℝ).continuous.comp hA
  have hAb (t : ℝ) : ‖ContinuousLinearMap.mul ℝ ℝ (A t)‖ ≤ MA :=
    (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℝ _).trans (by simpa only [Real.norm_eq_abs] using hAn t)
  have hinit : (a,b)=a • (1,0)+b • (0,1) := by ext <;> simp
  unfold scalarPhase scalarU scalarV
  rw [hinit,flow_add (block_continuous hAc hp) (by positivity : 0 ≤ 1+MA+Mp)
    (block_bound hMA hMp hAb hpn),
    flow_smul (block_continuous hAc hp) (by positivity : 0 ≤ 1+MA+Mp)
      (block_bound hMA hMp hAb hpn),
    flow_smul (block_continuous hAc hp) (by positivity : 0 ≤ 1+MA+Mp)
      (block_bound hMA hMp hAb hpn)]
  rfl

/-- Positivity is proved for the actual propagation columns, not imposed as
an assumption. The estimate is independent of the length of the leg. -/
theorem actual_scalar_leg_nonnegative {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ scalarU A p t ∧ 0 ≤ scalarV A p t := by
  have hpos (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
      a ≤ (scalarPhase A p a b t).1 ∧ 0 < (scalarPhase A p a b t).1 := by
    simpa only [scalarPhase_init] using scalar_value_positive hp hAp
      (scalarPhase_value_deriv hA hp hMA hMp hAn hpn a b)
      (scalarPhase_velocity_deriv hA hp hMA hMp hAn hpn a b)
      (by simpa only [scalarPhase_init] using ha)
      (by simpa only [scalarPhase_init] using hb) ht
  have hu : 1 ≤ scalarU A p t := (hpos 1 0 (by norm_num) (by norm_num)).1
  refine ⟨hu,?_⟩
  by_contra hn
  have hv : scalarV A p t < 0 := lt_of_not_ge hn
  let e := -scalarV A p t/(2*scalarU A p t)
  have hue : 0 < scalarU A p t := lt_of_lt_of_le (by norm_num) hu
  have he : 0 < e := div_pos (neg_pos.2 hv) (mul_pos (by norm_num) hue)
  have hh := (hpos e 1 he (by norm_num)).2
  rw [scalarPhase_linear hA hp hMA hMp hAn hpn] at hh
  have heval : e*scalarU A p t = -scalarV A p t/2 := by
    dsimp only [e]
    field_simp
  rw [heval,one_mul] at hh
  linarith

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_SmoothWord
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord

lemma step_deriv (j : ℕ) (t : ℝ) : HasDerivAt (step j) (bump j t) t :=
  ((step_smooth j).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t).hasDerivAt

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
lemma coefficient_succ (X : ℕ → A) (n : ℕ) (t : ℝ) :
    coefficient X (n+1) t=coefficient X n t+bump n t • X n := by
  simp [coefficient,Finset.sum_range_succ]

omit [CompleteSpace A] in
lemma coefficient_after (X : ℕ → A) (n : ℕ) {t : ℝ} (ht : 2*(n:ℝ) < t) :
    coefficient X n t=0 := by
  unfold coefficient
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
  rw [bump_zero_after (by linarith : 2*(i:ℝ)+2 < t),zero_smul]

lemma state_deriv (X : ℕ → A) (n : ℕ) (t : ℝ) :
    HasDerivAt (state X n) (coefficient X n t*state X n t) t := by
  induction n with
  | zero => simpa [state,coefficient] using hasDerivAt_const t (1:A)
  | succ n ih =>
    have he : HasDerivAt (fun s => NormedSpace.exp (step n s • X n))
        ((bump n t • X n)*NormedSpace.exp (step n t • X n)) t := by
      simpa only [Function.comp_def,smul_mul_assoc] using
        (hasDerivAt_exp_smul_const' (X n) (step n t)).scomp t (step_deriv n t)
    have hc : NormedSpace.exp (step n t • X n)*coefficient X n t=
        coefficient X n t*NormedSpace.exp (step n t • X n) := by
      by_cases ht : t ≤ 2*(n:ℝ)+1
      · rw [step_zero ht,zero_smul,NormedSpace.exp_zero,one_mul,mul_one]
      · rw [coefficient_after X n (by linarith : 2*(n:ℝ) < t),mul_zero,zero_mul]
    refine (he.mul ih).congr_deriv (Eq.symm ?_)
    · simp only [state,coefficient_succ,add_mul]
      rw [← mul_assoc _ (coefficient X n t),hc]
      noncomm_ring

omit [CompleteSpace A] in
lemma state_initial (X : ℕ → A) (n : ℕ) : state X n 0=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [state,step_zero (by positivity : (0:ℝ) ≤ 2*(n:ℝ)+1),zero_smul,
      NormedSpace.exp_zero,one_mul,ih]

omit [CompleteSpace A] in
/-- Exact ordered exponentials of actual smooth disjoint pulses. This is not
an approximation by piecewise-constant coefficient controls. -/
theorem state_endpoint (X : ℕ → A) (n : ℕ) {t : ℝ} (ht : 2*(n:ℝ) ≤ t) :
    state X n t=leftWord X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht' : 2*(n:ℝ)+2 ≤ t := by exact_mod_cast ht
    rw [state,step_one ht',one_smul,ih (by linarith),leftWord]

omit [CompleteSpace A] in
lemma coefficient_smooth (X : ℕ → A) (n : ℕ) : ContDiff ℝ ∞ (coefficient X n) := by
  apply ContDiff.sum
  intro i _
  exact (bump_smooth i).smul contDiff_const


omit [CompleteSpace A] in
lemma coefficient_before (X : ℕ → A) (n : ℕ) {t : ℝ} (ht : t < 1) :
    coefficient X n t=0 := by
  unfold coefficient
  apply Finset.sum_eq_zero
  intro i _
  rw [bump_zero_before (by have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith : t < 2*(i:ℝ)+1),zero_smul]

lemma unitState_deriv (X : ℕ → A) (n : ℕ) (t : ℝ) :
    HasDerivAt (unitState X n) (unitCoefficient X n t*unitState X n t) t := by
  unfold unitState unitCoefficient
  simpa only [unitState,unitCoefficient,Function.comp_def,smul_mul_assoc,mul_one] using
    (state_deriv X n (duration n*t)).scomp t ((hasDerivAt_id t).const_mul (duration n))

omit [CompleteSpace A] in
lemma unitCoefficient_smooth (X : ℕ → A) (n : ℕ) :
    ContDiff ℝ ∞ (unitCoefficient X n) := by
  unfold unitCoefficient
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => duration n)).smul
    ((coefficient_smooth X n).comp ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => duration n)).mul contDiff_id))

omit [CompleteSpace A] in
lemma unitState_initial (X : ℕ → A) (n : ℕ) : unitState X n 0=1 := by
  simpa only [unitState,mul_zero] using state_initial X n

omit [CompleteSpace A] in
lemma unitState_endpoint (X : ℕ → A) (n : ℕ) : unitState X n 1=leftWord X n := by
  apply state_endpoint
  simp only [duration,mul_one]
  linarith

omit [CompleteSpace A] in
lemma unitCoefficient_zero_outside (X : ℕ → A) (n : ℕ) {t : ℝ}
    (ht : t ∉ Set.Icc (0:ℝ) 1) : unitCoefficient X n t=0 := by
  simp only [Set.mem_Icc,not_and_or,not_le] at ht
  unfold unitCoefficient
  obtain ht | ht := ht
  · rw [coefficient_before X n (by nlinarith [duration_pos n]),smul_zero]
  · rw [coefficient_after X n (by unfold duration; nlinarith),smul_zero]

omit [CompleteSpace A] in
lemma unitCoefficient_bounded (X : ℕ → A) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖unitCoefficient X n t‖ ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (unitCoefficient_smooth X n).continuous.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0:ℝ) 1
  · exact (hM t ht).trans (le_max_left _ _)
  · rw [unitCoefficient_zero_outside X n ht,norm_zero]
    exact le_max_right _ _

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
lemma unitOperator_continuous (X : ℕ → A) (n : ℕ) :
    Continuous (unitOperator X n) :=
  (ContinuousLinearMap.mul ℝ A).continuous.comp (unitCoefficient_smooth X n).continuous

omit [CompleteSpace A] in
lemma unitOperator_bounded (X : ℕ → A) (n : ℕ) :
    ∃ M : ℝ,0 ≤ M ∧ ∀ t, ‖unitOperator X n t‖ ≤ M := by
  obtain ⟨M,hM,hb⟩ := unitCoefficient_bounded X n
  exact ⟨M,hM,fun t => (ContinuousLinearMap.opNorm_mul_apply_le ℝ A _).trans (hb t)⟩

/-- The genuine globally convergent Peano--Baker sum for a smooth disjoint
pulse is exactly the explicit ordered-exponential state, not a formal symbol. -/
lemma actual_flow_eq_state (X : ℕ → A) (n : ℕ) :
    LinearODE.flow (unitOperator X n) 1 = unitState X n := by
  obtain ⟨M,hM,hb⟩ := unitOperator_bounded X n
  apply LinearODE.solution_unique (t₀ := 0) hM hb
    (LinearODE.flow_hasDerivAt (unitOperator_continuous X n) hM hb 1)
  · exact unitState_deriv X n
  · simp only [LinearODE.flow_initial,unitState_initial]

/-- Exact endpoint realization, including the empty word, by actual smooth
compactly supported coefficients, with the true initial value 1. -/
theorem actual_flow_endpoint (X : ℕ → A) (n : ℕ) :
    LinearODE.flow (unitOperator X n) 1 1=leftWord X n := by
  rw [actual_flow_eq_state,unitState_endpoint]

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators
variable {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
lemma packetCoefficient_eq_coefficient (a : Fin n → ℝ) (X : Fin n → A) (t : ℝ) :
    packetCoefficient a X t=coefficient (extendWord a X) n t := by
  classical
  rw [coefficient,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [extendWord,dite_eq_left j.isLt,smul_smul]
  rw [mul_comm]

omit [CompleteSpace A] in
lemma unitPacketCoefficient_eq_unitCoefficient (a : Fin n → ℝ) (X : Fin n → A) (t : ℝ) :
    unitPacketCoefficient a X t=unitCoefficient (extendWord a X) n t := by
  rw [unitPacketCoefficient,unitCoefficient,packetCoefficient_eq_coefficient]

/-- The finite amplitude family used by the switched Berger estimates is
exactly the smooth word family, including its order, not merely asymptotic. -/
theorem actual_packet_endpoint (a : Fin n → ℝ) (X : Fin n → A) :
    LinearODE.flow (fun t => ContinuousLinearMap.mul ℝ A (unitPacketCoefficient a X t)) 1 1=
      leftWord (extendWord a X) n := by
  have he : (fun t => ContinuousLinearMap.mul ℝ A (unitPacketCoefficient a X t))=
      unitOperator (extendWord a X) n := by
    funext t
    rw [unitPacketCoefficient_eq_unitCoefficient]
    rfl
  rw [he]
  exact actual_flow_endpoint (extendWord a X) n

end HarmonicCounterexample.FiniteControl.SmoothWord

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Transmission
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [CompleteSpace E] in
/-- Peano--Baker construction is causal on the positive half line, before any
existence/summability assumption is imposed. -/
lemma term_history_eq {A B : ℝ → E →L[ℝ] E} {T : ℝ}
    (h : Set.EqOn A B (Set.Icc 0 T)) (x : E) (n : ℕ) :
    Set.EqOn (term A x n) (term B x n) (Set.Icc 0 T) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro t ht
    simp only [term]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    change A s (term A x n s)=B s (term B x n s)
    rw [h hsT,ih hsT]

omit [CompleteSpace E] in
lemma flow_history_eq {A B : ℝ → E →L[ℝ] E} {T : ℝ}
    (h : Set.EqOn A B (Set.Icc 0 T)) (x : E) :
    Set.EqOn (flow A x) (flow B x) (Set.Icc 0 T) := by
  intro t ht
  exact tsum_congr (fun n => term_history_eq h x n ht)

omit [CompleteSpace E] in
/-- Exact restart, independent of earlier coefficients, follows from interval
ODE uniqueness with the actual incoming value, not an artificially reset value. -/
lemma solution_unique_on_Icc {A : ℝ → E →L[ℝ] E} {M a b : ℝ}
    (hM : 0 ≤ M) (hb : ∀ t ∈ Set.Ico a b,‖A t‖ ≤ M) {f g : ℝ → E}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hf : ∀ t ∈ Set.Ico a b,HasDerivAt f (A t (f t)) t)
    (hg : ∀ t ∈ Set.Ico a b,HasDerivAt g (A t (g t)) t)
    (he : f a=g a) : Set.EqOn f g (Set.Icc a b) := by
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => Set.univ) (K := ⟨M,hM⟩)
    (fun t ht => ((A t).lipschitz.weaken (hb t ht)).lipschitzOnWith)
    hfc (fun t ht => (hf t ht).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    hgc (fun t ht => (hg t ht).hasDerivWithinAt) (fun _ _ => Set.mem_univ _) he

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_InsertedWord
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators ContDiff

/-- A fixed amplitude bound gives positive stretches for all sufficiently
long physical packets. The threshold is chosen before the amplitudes and
before any incoming ODE history. -/
theorem packetStretch_uniform_positive (n : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (a : Fin n → ℝ) (U T : ℝ),0 ≤ U →
      (∀ j,|a j| ≤ U) → 0 < T → 2*C*U ≤ T → ∀ t j,
      packetStretch a T t j ∈ Icc (1/2:ℝ) (3/2) := by
  classical
  choose Cs hCs hb using fun j : Fin n => packet_functions_bounded j
  let S : ℝ := ∑ j : Fin n,Cs j
  let C : ℝ := duration n*S
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => hCs j)
  have hC : 0 ≤ C := mul_nonneg (duration_pos n).le hS
  refine ⟨C,hC,?_⟩
  intro a U T hU ha hT hlong t j
  have hjS : Cs j ≤ S := Finset.single_le_sum (fun k _ => hCs k) (Finset.mem_univ j)
  have hbS : |bump j (duration n*t)| ≤ S := (hb j _).1.trans hjS
  have hn : duration n*(|a j| * |bump j (duration n*t)|) ≤ C*U := by
    calc
      _ ≤ duration n*(U*S) := mul_le_mul_of_nonneg_left
        (mul_le_mul (ha j) hbS (abs_nonneg _) hU) (duration_pos n).le
      _ = C*U := by dsimp [C] <;> ring
  have hsmall : |T⁻¹*duration n*(a j*bump j (duration n*t))| ≤ (1/2:ℝ) := by
    calc
      _ = (duration n*(|a j| * |bump j (duration n*t)|))/T := by
        rw [abs_mul,abs_mul,abs_mul,abs_inv,abs_of_pos hT,abs_of_pos (duration_pos n)]
        ring
      _ ≤ (C*U)/T := div_le_div_of_nonneg_right hn hT.le
      _ ≤ 1/2 := (div_le_iff₀ hT).2 (by linarith)
  have hh := abs_le.1 hsmall
  dsimp [packetStretch]
  constructor <;> linarith

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_15
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_15
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_14
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_14
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_14_r6c02a9_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_14_r6c02a9_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
lemma operator_history_eq {A B : ℝ → E →L[ℝ] E} {T : ℝ}
    (h : EqOn A B (Icc 0 T)) (p : ℝ → ℝ) (l : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    operatorValue A p l t=operatorValue B p l t ∧
    operatorVelocity A p l t=operatorVelocity B p l t := by
  have hblock : EqOn (block (leftAction A) p) (block (leftAction B) p) (Icc 0 T) := by
    intro s hs
    simp only [block,leftAction,h hs]
  have hh := flow_history_eq hblock (ContinuousLinearMap.id ℝ E,l • ContinuousLinearMap.id ℝ E) ht
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

/-- The actual center-regular Riccati value is causal, even though it is
represented by one globally defined Peano--Baker sum. -/
lemma slope_history_eq {A B : ℝ → E →L[ℝ] E} {T : ℝ}
    (h : EqOn A B (Icc 0 T)) (p : ℝ → ℝ) (l : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slope A p l t=slope B p l t := by
  obtain ⟨hv,hw⟩ := operator_history_eq h p l ht
  rw [slope,slope,hv,hw]

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_AngularStream
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.CausalConstruction
open Filter Set
open scoped Topology ContDiff

variable {P E : Type*}

lemma prefixes_zero {zero : P} {choose : ℕ → (ℕ → P) → P} {n j : ℕ} (h : n ≤ j) :
    prefixes zero choose n j=zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [prefixes,Function.update_of_ne (by omega : j ≠ n)]
      exact ih (by omega)

lemma prefixes_stable {zero : P} {choose : ℕ → (ℕ → P) → P} {n j : ℕ} (h : j < n) :
    prefixes zero choose n j=limitChoice zero choose j := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hj : j=n
      · subst j; simp [prefixes,limitChoice]
      · rw [prefixes,Function.update_of_ne hj]
        exact ih (by omega)

/-- Pure dependent choice in chronological order. The predicate may depend on
all past controls, but never on a fictitious future control. -/
theorem causal_choice (zero : P) (admissible : Set P)
    (good : ℕ → (ℕ → P) → P → Prop)
    (produce : ∀ j s,(∀ i < j,s i ∈ admissible) → (∀ i,j ≤ i → s i=zero) →
      ∃ x ∈ admissible,good j s x) :
    ∃ s : ℕ → P,(∀ j,s j ∈ admissible) ∧
      ∀ j,good j (fun i => if i < j then s i else zero) (s j) := by
  classical
  let choose (j : ℕ) (s : ℕ → P) : P :=
    if h : (∀ i < j,s i ∈ admissible) ∧ (∀ i,j ≤ i → s i=zero)
      then (produce j s h.1 h.2).choose else zero
  have hg : ∀ j,limitChoice zero choose j ∈ admissible ∧
      good j (prefixes zero choose j) (limitChoice zero choose j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hp : ∀ i < j,prefixes zero choose j i ∈ admissible := by
        intro i hi
        rw [prefixes_stable hi]
        exact (ih i hi).1
      have hz : ∀ i,j ≤ i → prefixes zero choose j i=zero := fun i hi => prefixes_zero hi
      have he : limitChoice zero choose j=(produce j (prefixes zero choose j) hp hz).choose := by
        change (if h : (∀ i < j,prefixes zero choose j i ∈ admissible) ∧
            (∀ i,j ≤ i → prefixes zero choose j i=zero)
          then (produce j (prefixes zero choose j) h.1 h.2).choose else zero)=_
        rw [dite_eq_left ⟨hp,hz⟩]
      rw [he]
      exact (produce j (prefixes zero choose j) hp hz).choose_spec
  refine ⟨limitChoice zero choose,fun j => (hg j).1,?_⟩
  intro j
  have he : prefixes zero choose j=(fun i => if i < j then limitChoice zero choose i else zero) := by
    funext i
    split_ifs with hi
    · exact prefixes_stable hi
    · exact prefixes_zero (by omega)
  rw [← he]
  exact (hg j).2

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
open Schedule

omit [NormedSpace ℝ E] in
/-- A future insertion cannot change a previous time, regardless of the
infinite tail of controls. This is the causality needed by regular ODEs. -/
lemma sum_causal {f g : ℕ → ℝ → E} {j : ℕ}
    (hf : ∀ i t,t ≤ time i → f i t=0)
    (hg : ∀ i t,t ≤ time i → g i t=0)
    (he : ∀ i < j,f i=g i) {t : ℝ} (ht : t ≤ time j) :
    (∑' i,f i t)=(∑' i,g i t) := by
  apply tsum_congr
  intro i
  by_cases hi : i<j
  · rw [he i hi]
  · have hti : t ≤ time i := ht.trans (time_strictMono.monotone (by omega))
    rw [hf i t hti,hg i t hti]

end HarmonicCounterexample.CausalConstruction

end

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Schedule Pulses FiniteControl.SmoothWord
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma angular_causal (r : ℝ) (b D0 : E) (D : Fin n → E) {s s' : ℕ → Fin n → ℝ}
    (qstar : ℝ) (j0 : ℕ) {j : ℕ} (he : ∀ i < j,s i=s' i) {t : ℝ} (ht : t ≤ time j) :
    angular r b D0 D s qstar j0 t=angular r b D0 D s' qstar j0 t := by
  unfold angular
  congr 1
  apply CausalConstruction.sum_causal (active_before r b D s j0) (active_before r b D s' j0) ?_ ht
  intro i hi
  funext u
  dsimp [activeIncrement]
  split_ifs <;> simp [increment,he i hi]

end HarmonicCounterexample.AngularStream

end

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Filter Schedule Pulses FiniteControl.SmoothWord
open scoped ContDiff Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma active_summable (r : ℝ) (b : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    (j0 : ℕ) (t : ℝ) : Summable (fun j => activeIncrement r b D s j0 j t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (time_atTop.eventually_ge_atTop t)
  apply summable_of_ne_finset_zero (s:=Finset.range N)
  intro j hj
  apply active_before r b D s j0 j t
  exact hN j (by simpa only [Finset.mem_range,not_lt] using hj)

/-- Updating a previously zero pulse is exactly the actual smooth insertion,
not merely equality of an ideal packet. -/
lemma angular_update (r : ℝ) (b D0 : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    (x : Fin n → ℝ) (qstar : ℝ) {j0 j : ℕ} (hj : j0 ≤ j) (hz : s j=0) (t : ℝ) :
    angular r b D0 D (Function.update s j x) qstar j0 t=
      angular r b D0 D s qstar j0 t+
        (nonlinearBergerWord r b D x (pulse j) ((t-time j)/pulse j)-b) := by
  classical
  have he : (fun i => if i=j then 0 else activeIncrement r b D (Function.update s j x) j0 i t)=
      (fun i => if i=j then 0 else activeIncrement r b D s j0 i t) := by
    funext i
    split_ifs with hi
    · rfl
    · dsimp [activeIncrement];split_ifs <;> simp [increment,Function.update_of_ne hi]
  have hz' : activeIncrement r b D s j0 j t=0 := by
    dsimp [activeIncrement];rw [ite_eq_left hj];exact increment_zero r b D hz t
  rw [angular,angular,(active_summable r b D (Function.update s j x) j0 t).tsum_eq_add_tsum_ite j,
    (active_summable r b D s j0 t).tsum_eq_add_tsum_ite j,he,hz',zero_add]
  simp only [activeIncrement,ite_eq_left hj,increment,Function.update_self]
  abel

lemma coefficient_update (r : ℝ) (b D0 : E) (D : Fin n → E) (s : ℕ → Fin n → ℝ)
    (x : Fin n → ℝ) (qstar : ℝ) (α : ℝ → ℝ) {j0 j : ℕ} (hj : j0 ≤ j) (hz : s j=0) :
    (fun t => α t • angular r b D0 D (Function.update s j x) qstar j0 t)=
      insertWord (fun t => α t • angular r b D0 D s qstar j0 t) α r b D x (time j) (pulse j) := by
  funext t
  rw [angular_update r b D0 D s x qstar hj hz t,smul_add]
  rfl

end HarmonicCounterexample.AngularStream

end

noncomputable section


namespace HarmonicCounterexample.AngularStream
open Set Schedule Pulses FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [NeZero n]

attribute [local instance] OAI.HarmonicCounterexample.AngularStream.instNormedAddCommGroupContinuousLinearMapRealId_solutions
attribute [local instance] OAI.HarmonicCounterexample.AngularStream.instNormedSpaceRealContinuousLinearMapId_solutions
lemma angular_symmetric (r B : ℝ) (D0 : E →L[ℝ] E) (D : Fin n → E →L[ℝ] E)
    (s : ℕ → Fin n → ℝ) {qstar : ℝ} (hq : 1 ≤ qstar) (j0 : ℕ)
    (hpos : ∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2))
    (hD : ∀ d x y,inner ℝ (direction D0 D d x) y=inner ℝ x (direction D0 D d y))
    (t : ℝ) (x y : E) :
    inner ℝ (angular r (B • (1:E →L[ℝ] E)) D0 D s qstar j0 t x) y=
      inner ℝ x (angular r (B • (1:E →L[ℝ] E)) D0 D s qstar j0 t y) := by
  obtain ⟨d,q,_,he⟩ := angular_representation r (B • (1:E →L[ℝ] E)) D0 D s hq j0 hpos t
  rw [he]
  simp only [PulseTaylor.angular,add_apply,smul_apply,
    one_apply_eq_self,inner_add_left,inner_add_right,real_inner_smul_left,
    inner_smul_right,hD d x y]

omit [NeZero n] in
/-- The preceding round rest is round even for the first active period, whose
entire previous history is round. This uniformity is essential for recursion. -/
lemma angular_rest (r : ℝ) (b D0 : E →L[ℝ] E) (D : Fin n → E →L[ℝ] E)
    (s : ℕ → Fin n → ℝ) {qstar t : ℝ} {j0 j : ℕ}
    (hlo : time j+3*pulse j+dwell j ≤ t) (hhi : t ≤ time (j+1)) :
    angular r b D0 D s qstar j0 t=b := by
  by_cases hj : j0 ≤ j
  · rw [angular_leg r b D0 D s hj (by linarith [pulse_pos j,dwell_pos j]) hhi]
    have hb : base qstar j0 t=1 := Pulses.profile_rest (by simp) (by simp) hj hlo hhi
    rw [hb,PulseTaylor.angular_one]
  · apply angular_initial r b D0 D s
    exact hhi.trans (time_strictMono.monotone (by omega))

end HarmonicCounterexample.AngularStream

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Attainment
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology

namespace HarmonicCounterexample.Transmission

/-- The robust local attainment argument, with constants independent of the
preceding pulse history. This is a genuine zero, not an approximate inverse. -/
theorem robust_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) (f' : E → E →L[ℝ] E)
    (A : E ≃L[ℝ] E) {r : ℝ} (hr : 0 < r)
    (hderiv : ∀ x ∈ Metric.closedBall (0 : E) r, HasFDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Metric.closedBall (0 : E) r,
      ‖ContinuousLinearMap.id ℝ E - A.symm.toContinuousLinearMap.comp (f' x)‖ ≤ 1 / 2)
    (hstart : ‖A.symm (f 0)‖ ≤ r / 2) :
    ∃ x ∈ Metric.closedBall (0 : E) r, f x = 0 := by
  let F : E → E := fun x => x - A.symm (f x)
  have hFderiv : ∀ x ∈ Metric.closedBall (0 : E) r,
      HasFDerivWithinAt F
        (ContinuousLinearMap.id ℝ E - A.symm.toContinuousLinearMap.comp (f' x))
        (Metric.closedBall (0 : E) r) x := by
    intro x hx
    exact ((hasFDerivAt_id x).sub
      (A.symm.toContinuousLinearMap.hasFDerivAt.comp x (hderiv x hx))).hasFDerivWithinAt
  have hFbound {x y : E} (hx : x ∈ Metric.closedBall (0 : E) r)
      (hy : y ∈ Metric.closedBall (0 : E) r) :
      ‖F y - F x‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hFderiv hbound
      (convex_closedBall (0 : E) r) hx hy
  have hzero : (0 : E) ∈ Metric.closedBall (0 : E) r := by simp [hr.le]
  have hmap : Set.MapsTo F (Metric.closedBall (0 : E) r)
      (Metric.closedBall (0 : E) r) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have h := hFbound hzero (by simpa using hx)
    have h0 : ‖F 0‖ ≤ r / 2 := by simpa [F] using hstart
    have htri := norm_add_le (F x - F 0) (F 0)
    simp only [sub_add_cancel, sub_zero] at htri h
    linarith
  let Fball : Metric.closedBall (0 : E) r → Metric.closedBall (0 : E) r :=
    fun x => ⟨F x, hmap x.property⟩
  have hcon : ContractingWith (1 / 2 : NNReal) Fball := by
    constructor
    · norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (F x) (F y) ≤ (↑(1 / 2 : NNReal) : ℝ) * dist (x : E) (y : E)
      simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat] using hFbound y.property x.property
  have : Nonempty (Metric.closedBall (0 : E) r) := ⟨⟨0, hzero⟩⟩
  have : CompleteSpace (Metric.closedBall (0 : E) r) := Metric.isClosed_closedBall.completeSpace_coe
  let x := ContractingWith.fixedPoint Fball hcon
  have hfix := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hcon)
  have hf : A.symm (f x) = 0 := by
    change (x : E) - A.symm (f x) = (x : E) at hfix
    exact sub_eq_self.mp hfix
  refine ⟨x, x.property, ?_⟩
  exact A.symm.injective (by simpa using hf)

end HarmonicCounterexample.Transmission

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology

namespace HarmonicCounterexample.FiniteControl
open Matrix
open scoped BigOperators Matrix.Norms.Operator
variable {β : Type*} {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]

lemma tracefreeProjection_subtype (X : tracefreeProduct' (ι:=ι)) :
    tracefreeProjection X=X := by
  apply Subtype.ext
  funext b
  change (X : MatrixProduct' (ι:=ι)) b-meanTrace (X : MatrixProduct' (ι:=ι)) b • 1=(X : MatrixProduct' (ι:=ι)) b
  simp only [meanTrace,X.property b,zero_div,zero_smul,sub_zero]

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology

namespace HarmonicCounterexample.Transmission
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The manuscript's two quarter bounds imply its half contraction, without
any implicit inverse-function robustness assertion. -/
theorem robust_zero_of_comparison (f : E → E) (f' g' : E → E →L[ℝ] E)
    (A : E ≃L[ℝ] E) {r : ℝ} (hr : 0 < r)
    (hderiv : ∀ x ∈ Metric.closedBall (0:E) r,HasFDerivAt f (f' x) x)
    (hbase : ∀ x ∈ Metric.closedBall (0:E) r,
      ‖ContinuousLinearMap.id ℝ E-A.symm.toContinuousLinearMap.comp (g' x)‖ ≤ 1/4)
    (herr : ∀ x ∈ Metric.closedBall (0:E) r,
      ‖A.symm.toContinuousLinearMap.comp (f' x-g' x)‖ ≤ 1/4)
    (hstart : ‖A.symm (f 0)‖ ≤ r/2) :
    ∃ x ∈ Metric.closedBall (0:E) r,f x=0 := by
  apply robust_zero f f' A hr hderiv _ hstart
  intro x hx
  have he : ContinuousLinearMap.id ℝ E-A.symm.toContinuousLinearMap.comp (f' x)=
      (ContinuousLinearMap.id ℝ E-A.symm.toContinuousLinearMap.comp (g' x))-
        A.symm.toContinuousLinearMap.comp (f' x-g' x) := by
    rw [ContinuousLinearMap.comp_sub]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith [hbase x hx,herr x hx])

end HarmonicCounterexample.Transmission

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology

namespace HarmonicCounterexample.Transmission
open Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A single comparison ball is selected from the finite control word, before
any history or period is given. Continuity of its derivative is sufficient. -/
theorem comparison_ball (g' : E → E →L[ℝ] E) (A : E ≃L[ℝ] E)
    (hc : ContinuousAt g' 0) (h0 : g' 0=A.toContinuousLinearMap) :
    ∃ r : ℝ,0 < r ∧ ∀ x ∈ Metric.closedBall (0:E) r,
      ‖ContinuousLinearMap.id ℝ E-A.symm.toContinuousLinearMap.comp (g' x)‖ ≤ 1/4 := by
  let F : E → E →L[ℝ] E := fun x =>
    ContinuousLinearMap.id ℝ E-A.symm.toContinuousLinearMap.comp (g' x)
  have hF : ContinuousAt F 0 := continuousAt_const.sub (continuousAt_const.clm_comp hc)
  have hF0 : F 0=0 := by
    ext x
    simp [F,h0]
  have he : ∀ᶠ x in 𝓝 (0:E),‖F x‖ < (1:ℝ)/4 :=
    hF.norm.preimage_mem_nhds (Iio_mem_nhds (by rw [hF0,norm_zero]; norm_num))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.1 he
  refine ⟨r/2,half_pos hr,fun x hx => (hsub ?_).le⟩
  rw [Metric.mem_ball]
  exact lt_of_le_of_lt hx (half_lt_self hr)

end HarmonicCounterexample.Transmission

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology

namespace HarmonicCounterexample.Transmission
open Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The fixed local chart radius and C1 tolerance are selected BEFORE any
actual history-dependent map. The attained point stays in any prescribed
open neighborhood of the target, in particular the positive-trace branch. -/
theorem uniform_projected_attainment
    (Φ : E → F) (Φ' : E → E →L[ℝ] F) (L : F →L[ℝ] E) (A : E ≃L[ℝ] E)
    (hΦ : ContinuousAt Φ 0) (hΦ' : ContinuousAt Φ' 0)
    (hzero : L (Φ 0)=0) (hjet : L.comp (Φ' 0)=A.toContinuousLinearMap)
    {U : Set F} (hU : IsOpen U) (htgt : Φ 0 ∈ U) :
    ∃ r ε : ℝ,0 < r ∧ 0 < ε ∧
      ∀ (Ψ : E → F) (Ψ' : E → E →L[ℝ] F),
        (∀ x ∈ Metric.closedBall (0:E) r,HasFDerivAt Ψ (Ψ' x) x) →
        (∀ x ∈ Metric.closedBall (0:E) r,‖Ψ x-Φ x‖ ≤ ε) →
        (∀ x ∈ Metric.closedBall (0:E) r,‖Ψ' x-Φ' x‖ ≤ ε) →
        ∃ x ∈ Metric.closedBall (0:E) r,L (Ψ x)=0 ∧ Ψ x ∈ U := by
  obtain ⟨r₀,hr₀,hball⟩ := comparison_ball (fun x => L.comp (Φ' x)) A
    (continuousAt_const.clm_comp hΦ') hjet
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds htgt)
  have hnear : ∀ᶠ x in 𝓝 (0:E),‖Φ x-Φ 0‖ < δ/2 := by
    have hc : ContinuousAt (fun x => ‖Φ x-Φ 0‖) 0 :=
      (hΦ.sub continuousAt_const).norm
    exact hc.preimage_mem_nhds (Iio_mem_nhds (by simpa using half_pos hδ))
  obtain ⟨r₁,hr₁,hr₁near⟩ := Metric.mem_nhds_iff.1 hnear
  let r : ℝ := min r₀ (r₁/2)
  have hr : 0 < r := lt_min hr₀ (half_pos hr₁)
  have hr0 : r ≤ r₀ := min_le_left _ _
  have hr1 : r < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁)
  let K : ℝ := ‖A.symm.toContinuousLinearMap‖*‖L‖+1
  have hK : 0 < K := by dsimp [K] <;> positivity
  have hKL : ‖A.symm.toContinuousLinearMap‖*‖L‖ ≤ K := by dsimp [K] <;> linarith
  let ε : ℝ := min (1/(4*K)) (min (r/(2*K)) (δ/2))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (half_pos hδ))
  have he1 : K*ε ≤ 1/4 := by
    have he := mul_le_mul_of_nonneg_left (min_le_left (1/(4*K)) (min (r/(2*K)) (δ/2))) hK.le
    apply he.trans_eq
    field_simp
  have he2 : K*ε ≤ r/2 := by
    have he := mul_le_mul_of_nonneg_left
      ((min_le_right (1/(4*K)) (min (r/(2*K)) (δ/2))).trans (min_le_left _ _)) hK.le
    apply he.trans_eq
    field_simp
  have heδ : ε ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,ε,hr,hε,fun Ψ Ψ' hd hv hj => ?_⟩
  have hsub (x : E) (hx : x ∈ Metric.closedBall (0:E) r) :
      x ∈ Metric.closedBall (0:E) r₀ := le_trans hx hr0
  have hzeroBall : (0:E) ∈ Metric.closedBall (0:E) r := by simp [hr.le]
  obtain ⟨x,hx,hxzero⟩ := robust_zero_of_comparison (fun x => L (Ψ x))
    (fun x => L.comp (Ψ' x)) (fun x => L.comp (Φ' x)) A hr
    (fun x hx => L.hasFDerivAt.comp x (hd x hx))
    (fun x hx => hball x (hsub x hx)) (by
      intro x hx
      rw [← ContinuousLinearMap.comp_sub]
      calc
        _ ≤ ‖A.symm.toContinuousLinearMap‖*‖L.comp (Ψ' x-Φ' x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖A.symm.toContinuousLinearMap‖*(‖L‖*‖Ψ' x-Φ' x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = (‖A.symm.toContinuousLinearMap‖*‖L‖)*‖Ψ' x-Φ' x‖ := (mul_assoc _ _ _).symm
        _ ≤ K*ε := mul_le_mul hKL (hj x hx) (norm_nonneg _) hK.le
        _ ≤ 1/4 := he1) (by
      have he : L (Ψ 0)=L (Ψ 0-Φ 0) := by rw [map_sub,hzero,sub_zero]
      rw [he]
      calc
        _ ≤ ‖A.symm.toContinuousLinearMap‖*‖L (Ψ 0-Φ 0)‖ :=
          A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖A.symm.toContinuousLinearMap‖*(‖L‖*‖Ψ 0-Φ 0‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
        _ = (‖A.symm.toContinuousLinearMap‖*‖L‖)*‖Ψ 0-Φ 0‖ := (mul_assoc _ _ _).symm
        _ ≤ K*ε := mul_le_mul hKL (hv 0 hzeroBall) (norm_nonneg _) hK.le
        _ ≤ r/2 := he2)
  refine ⟨x,hx,hxzero,hδU ?_⟩
  rw [Metric.mem_ball,dist_eq_norm]
  have hn : ‖Φ x-Φ 0‖ < δ/2 := hr₁near (lt_of_le_of_lt hx hr1)
  have he : Ψ x-Φ 0=(Ψ x-Φ x)+(Φ x-Φ 0) := by abel
  rw [he]
  have ht := norm_add_le (Ψ x-Φ x) (Φ x-Φ 0)
  linarith [hv x hx]

end HarmonicCounterexample.Transmission

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology

namespace HarmonicCounterexample.Transmission
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Factoring the entire diagonal leg; unlike factoring only the dwell, no
large diagonal anisotropy is left inside the error term. Multiplication order
is the literal source order `D * permutation`. -/
lemma full_leg_factor (U V P B : R) (θ : ℝ) (D : Rˣ)
    (hD : (D:R)=U+θ • V) :
    (↑D⁻¹:R)*((U+V*P)*B)=
      (1+((↑D⁻¹:R)*V)*(P-θ • (1:R)))*B := by
  have he : U+V*P=(D:R)+V*(P-θ • (1:R)) := by
    rw [hD,mul_sub,mul_smul_comm,mul_one]
    abel
  rw [he,← mul_assoc,mul_add,Units.inv_mul]
  simp only [mul_assoc]

lemma wholePeriodJet_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K Q B : R) (Q' B' : H →L[ℝ] R) (v : H) :
    wholePeriodJet K Q B Q' B' v=(1+K*Q)*(B' v)+(K*(Q' v))*B := rfl

lemma wholePeriod_hasFDerivAt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : R) {Q B : H → R} {Q' B' : H →L[ℝ] R} {x : H}
    (hQ : HasFDerivAt Q Q' x) (hB : HasFDerivAt B B' x) :
    HasFDerivAt (fun y => wholePeriod K (Q y) (B y))
      (wholePeriodJet K (Q x) (B x) Q' B') x := by
  have hd := ((hasFDerivAt_const (1:R) x).add
    ((hasFDerivAt_const K x).mul' hQ)).mul' hB
  refine hd.congr_fderiv (Eq.symm ?_)
  · ext v
    simp [wholePeriodJet,smul_eq_mul,add_mul]

omit [NormedAlgebra ℝ R] in
lemma wholePeriod_value_error {K Q B H : R} {K₀ ε H₀ : ℝ}
    (hK : ‖K‖ ≤ K₀) (hQ : ‖Q‖ ≤ ε) (hB : ‖B-H‖ ≤ ε) (hH : ‖H‖ ≤ H₀) :
    ‖wholePeriod K Q B-H‖ ≤ ε+K₀*ε*(H₀+ε) := by
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans hK
  have hε : 0 ≤ ε := (norm_nonneg _).trans hQ
  have hBn : ‖B‖ ≤ H₀+ε := by
    have hn := norm_add_le H (B-H)
    rw [add_sub_cancel] at hn
    linarith
  have he : wholePeriod K Q B-H=(B-H)+(K*Q)*B := by
    simp only [wholePeriod,add_mul,one_mul];abel
  rw [he]
  calc
    _ ≤ ‖B-H‖+‖(K*Q)*B‖ := norm_add_le _ _
    _ ≤ ε+K₀*ε*(H₀+ε) := by
      apply add_le_add hB
      exact (norm_mul_le _ _).trans
        (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul hK hQ (norm_nonneg _) hK₀)) hBn (norm_nonneg _) (mul_nonneg hK₀ hε))

lemma wholePeriod_jet_error {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K Q B Hval : R} {Q' B' H' : H →L[ℝ] R} {K₀ ε H₀ H₁ : ℝ}
    (hK : ‖K‖ ≤ K₀) (hQ : ‖Q‖ ≤ ε) (hB : ‖B-Hval‖ ≤ ε)
    (hH : ‖Hval‖ ≤ H₀) (hQ' : ‖Q'‖ ≤ ε) (hB' : ‖B'-H'‖ ≤ ε)
    (hH' : ‖H'‖ ≤ H₁) :
    ‖wholePeriodJet K Q B Q' B'-H'‖ ≤
      ε+K₀*ε*(H₁+ε)+K₀*ε*(H₀+ε) := by
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans hK
  have hε : 0 ≤ ε := (norm_nonneg _).trans hQ
  have hH₀ : 0 ≤ H₀ := (norm_nonneg _).trans hH
  have hH₁ : 0 ≤ H₁ := (norm_nonneg _).trans hH'
  have hnB : ‖B‖ ≤ H₀+ε := by
    have he := norm_add_le Hval (B-Hval)
    rw [add_sub_cancel] at he
    linarith
  have hnB' : ‖B'‖ ≤ H₁+ε := by
    have he := norm_add_le H' (B'-H')
    rw [add_sub_cancel] at he
    linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : (wholePeriodJet K Q B Q' B'-H') v=
      (B'-H') v+(K*Q)*(B' v)+(K*(Q' v))*B := by
    simp only [sub_apply,wholePeriodJet_apply,add_mul,one_mul]
    abel
  rw [he]
  have hb0 : ‖(B'-H') v‖ ≤ ε*‖v‖ :=
    ((B'-H').le_opNorm v).trans (mul_le_mul_of_nonneg_right hB' (norm_nonneg _))
  have hb1 : ‖B' v‖ ≤ (H₁+ε)*‖v‖ :=
    (B'.le_opNorm v).trans (mul_le_mul_of_nonneg_right hnB' (norm_nonneg _))
  have hqv : ‖Q' v‖ ≤ ε*‖v‖ :=
    (Q'.le_opNorm v).trans (mul_le_mul_of_nonneg_right hQ' (norm_nonneg _))
  calc
    _ ≤ ‖(B'-H') v‖+‖(K*Q)*(B' v)‖+‖(K*(Q' v))*B‖ := norm_add₃_le
    _ ≤ ε*‖v‖+(K₀*ε)*((H₁+ε)*‖v‖)+(K₀*(ε*‖v‖))*(H₀+ε) := by
      apply add_le_add
      · apply add_le_add hb0
        exact (norm_mul_le _ _).trans (mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul hK hQ (norm_nonneg _) hK₀)) hb1
          (norm_nonneg _) (mul_nonneg hK₀ hε))
      · exact (norm_mul_le _ _).trans (mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul hK hqv (norm_nonneg _) hK₀)) hnB
          (norm_nonneg _) (by positivity))
    _ = _ := by ring

end HarmonicCounterexample.Transmission

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_EndpointBounds
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff
variable {H A : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {n : ℕ}
lemma leftWord_differentiableAt (X : ℕ → H → A) {x : H}
    (hX : ∀ j,DifferentiableAt ℝ (X j) x) (m : ℕ) :
    DifferentiableAt ℝ (fun y => leftWord (fun j => X j y) m) x := by
  induction m with
  | zero => exact differentiableAt_const _
  | succ m ih =>
    exact (((contDiff_iff_contDiffAt.2 (fun z => (NormedSpace.exp_analytic (𝕂:=ℝ) z).contDiffAt) : ContDiff ℝ ∞ (NormedSpace.exp : A → A)) : ContDiff ℝ ∞ (NormedSpace.exp : A → A)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).differentiableAt.comp x (hX m) |>.mul ih

lemma actual_packet_differentiableAt (amps : Fin n → H → ℝ) (X : Fin n → A)
    {x : H} (ha : ∀ j,DifferentiableAt ℝ (amps j) x) :
    DifferentiableAt ℝ (fun y => LinearODE.flow (fun t => ContinuousLinearMap.mul ℝ A
      (unitPacketCoefficient (fun j => amps j y) X t)) 1 1) x := by
  simp_rw [actual_packet_endpoint]
  apply leftWord_differentiableAt
  intro j
  by_cases hj : j < n
  · simpa only [extendWord,dite_eq_left hj,Pi.smul_apply,Pi.smul_apply',smul_eq_mul] using (ha ⟨j,hj⟩).smul_const (X ⟨j,hj⟩)
  · simpa only [extendWord,dite_eq_right hj] using (differentiableAt_const (0:A) : DifferentiableAt ℝ (fun _ : H => (0:A)) x)

lemma leftWord_contDiff (X : ℕ → H → A) (hX : ∀ j,ContDiff ℝ ∞ (X j)) (m : ℕ) :
    ContDiff ℝ ∞ (fun y => leftWord (fun j => X j y) m) := by
  induction m with
  | zero => exact contDiff_const
  | succ m ih => exact ((contDiff_iff_contDiffAt.2 (fun z => (NormedSpace.exp_analytic (𝕂:=ℝ) z).contDiffAt) : ContDiff ℝ ∞ (NormedSpace.exp : A → A)).comp (hX m)).mul ih

lemma actual_packet_contDiff (amps : Fin n → H → ℝ) (X : Fin n → A)
    (ha : ∀ j,ContDiff ℝ ∞ (amps j)) :
    ContDiff ℝ ∞ (fun y => LinearODE.flow (fun t => ContinuousLinearMap.mul ℝ A
      (unitPacketCoefficient (fun j => amps j y) X t)) 1 1) := by
  simp_rw [actual_packet_endpoint]
  apply leftWord_contDiff
  intro j
  by_cases hj : j < n
  · simpa only [extendWord,dite_eq_left hj,Pi.smul_apply,Pi.smul_apply',smul_eq_mul] using (ha ⟨j,hj⟩).smul_const (X ⟨j,hj⟩)
  · simpa only [extendWord,dite_eq_right hj] using (contDiff_const : ContDiff ℝ ∞ (fun _ : H => (0:A)))
end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set
open scoped ContDiff BigOperators Matrix.Norms.Frobenius
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma linear_C1_error (L : E →L[ℝ] F) {f g : H → E} {x : H} {η : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : max ‖f x-g x‖ ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ η) :
    max ‖L (f x)-L (g x)‖
      ‖fderiv ℝ (fun y => L (f y)) x-fderiv ℝ (fun y => L (g y)) x‖ ≤ ‖L‖*η := by
  apply max_le
  · rw [← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans he) (norm_nonneg _))
  · change ‖fderiv ℝ (L ∘ f) x-fderiv ℝ (L ∘ g) x‖ ≤ ‖L‖*η
    rw [(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv,
      (L.hasFDerivAt.comp x hg.hasFDerivAt).fderiv,← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans he) (norm_nonneg _))

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open HarmonicCounterexample.FiniteControl.SmoothWord
open scoped Matrix.Norms.Frobenius
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_29
lemma orthogonalMatrix_exp (b : OrthonormalBasis ι ℝ E) (X : E →L[ℝ] E) :
    orthogonalMatrix b (NormedSpace.exp X)=NormedSpace.exp (orthogonalMatrix b X) := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp (orthogonalMatrixAlgHom b) (orthogonalMatrix b).continuous X

lemma orthogonalMatrix_leftWord (b : OrthonormalBasis ι ℝ E) (X : ℕ → E →L[ℝ] E) (n : ℕ) :
    orthogonalMatrix b (leftWord X n)=leftWord (fun j => orthogonalMatrix b (X j)) n := by
  induction n with
  | zero => exact orthogonalMatrix_one b
  | succ n ih =>
    rw [leftWord,orthogonalMatrix_mul,orthogonalMatrix_exp,ih]
    rfl

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_29
/-- Orthonormal coordinates of the genuine chronological ideal packet. -/
lemma orthogonalMatrix_packet (b : OrthonormalBasis ι ℝ E) {n : ℕ}
    (a : Fin n → ℝ) (X : Fin n → E →L[ℝ] E) :
    orthogonalMatrix b (flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
      (unitPacketCoefficient a X t)) 1 1)=
      flow (fun t => ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)
        (unitPacketCoefficient a (fun j => orthogonalMatrix b (X j)) t)) 1 1 := by
  rw [actual_packet_endpoint,actual_packet_endpoint,orthogonalMatrix_leftWord]
  congr 1
  funext j
  by_cases hj : j < n
  · simp only [extendWord,dite_eq_left hj,map_smul]
  · simp only [extendWord,dite_eq_right hj,map_zero]

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι κ : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_30
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_30
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_24_r6c02a9_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_24_r6c02a9_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_24_r6c02a9_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_24_r6c02a9_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_10
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_10_r6c02a9_1 : NormedSpace ℝ (H →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_11
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_11_r6c02a9_1 : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
theorem compact_inserted_matrix_C1 (basis : OrthonormalBasis ι ℝ E)
    (hbasis : OrthonormalBasis κ ℝ H) {K : Set H} (hK : IsCompact K)
    (r B β p₀ θ γ M : ℝ) (D : Fin n → E →L[ℝ] E)
    (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
    (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hθ : 0 < θ) (hγ : 0 < γ)
    (hden : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ ρ C : ℝ,1 ≤ T₀ ∧ 0 < ρ ∧ 1 ≤ C ∧ ∀ T ≥ T₀,
      ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (MH Mb l B₀ a δ ε : ℝ)
        (S : Set H), IsOpen S → IsPreconnected S → S ⊆ K →
      ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → Continuous b → 0 ≤ MH → 0 ≤ Mb →
      (∀ t,|α t| ≤ M) → (∀ t,0 ≤ α t) → (∀ t,|b t| ≤ Mb) →
      (∀ t,‖history t‖ ≤ MH) → (∀ t v,0 ≤ inner ℝ v (history t v)) →
      (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
      0 < l → (∀ t ≤ 0,∀ v,history t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
      0 ≤ a → 0 ≤ δ → 0 ≤ ε →
      (∀ t ∈ Icc a (a+T),|α t-β| ≤ δ) → (∀ t ∈ Icc a (a+T),|b t-p₀| ≤ δ) →
      (∀ t ∈ Icc a (a+T),γ ≤ b t) →
      δ+T⁻¹+ε ≤ ρ →
      ‖orthogonalMatrix basis (slope history b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
      let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
      let v := fun t => scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ (max 0 (t-a))
      let W := fun x => orthogonalMatrix basis (flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
        (unitPacketCoefficient (fun j => amps j x) (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) t)) 1 1)
      let Y := fun x => orthogonalMatrix basis (Real.exp (-(∫ t in a..a+T,v t)) •
        (operatorValue (A x) b l (a+T)*Ring.inverse (operatorValue (A x) b l a)))
      let Q := fun x => orthogonalMatrix basis (slope (A x) b l (a+T))-θ • (1:Matrix ι ι ℝ)
      ∀ x ∈ S,DifferentiableAt ℝ Y x ∧ DifferentiableAt ℝ Q x ∧
        max (max ‖Y x-W x‖ ‖fderiv ℝ Y x-fderiv ℝ W x‖)
          (max ‖Q x‖ ‖fderiv ℝ Q x‖) ≤ C*(δ+T⁻¹+ε) := by
  obtain ⟨T₀,ρ,C,hT₀,hρ,hC,hworks⟩ := compact_inserted_linear_C1 basis hbasis hK
    r B β p₀ θ γ M D hD hBD hM hB hθ hγ hden hroot amps amps' ha hc hd
  let L := orthogonalMatrix basis
  have hL : 1 ≤ max 1 ‖L‖ := le_max_left _ _
  refine ⟨T₀,ρ,max 1 ‖L‖*C,hT₀,hρ,(by nlinarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ C by linarith)]),?_⟩
  intro T hT history α b MH Mb l B₀ a δ ε S hS hSc hSK hhistory hα hb hMH hMb hnα hαpos hnb
    hnHistory hhPos hround hl hcenter hbcenter ha₀ hδ hε hαclose hbclose hγb hsmall heps
  dsimp only
  intro x hx
  obtain ⟨hY,hQ,he⟩ := hworks T hT history α b MH Mb l B₀ a δ ε S hS hSc hSK hhistory hα hb hMH hMb
    hnα hαpos hnb hnHistory hhPos hround hl hcenter hbcenter ha₀ hδ hε hαclose hbclose hγb
    hsmall heps x hx
  have hW := actual_packet_differentiableAt amps
    (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) (fun j => (ha x (hSK hx) j).differentiableAt)
  have hd0 : 0 ≤ δ+T⁻¹+ε := by
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hT)
    positivity
  refine ⟨L.differentiableAt.comp x hY,hQ,max_le ?_ ?_⟩
  · exact (linear_C1_error L hY hW ((le_max_left _ _).trans he)).trans
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) ‖L‖) (mul_nonneg (by linarith : 0 ≤ C) hd0))
  · apply ((le_max_right _ _).trans he).trans
    have hc0 : 0 ≤ C*(δ+T⁻¹+ε) := mul_nonneg (by linarith) hd0
    rw [mul_assoc]
    exact le_mul_of_one_le_left hc0 hL

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open scoped BigOperators
variable {β H : Type*} [Fintype β] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F : β → Type*} [∀ i,NormedAddCommGroup (F i)] [∀ i,NormedSpace ℝ (F i)]

lemma pi_linear_difference_bound (f g : (i : β) → H →L[ℝ] F i) {η : ℝ}
    (hη : 0 ≤ η) (he : ∀ i,‖f i-g i‖ ≤ η) :
    ‖ContinuousLinearMap.pi f-ContinuousLinearMap.pi g‖ ≤ η := by
  apply ContinuousLinearMap.opNorm_le_bound _ hη
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hη (norm_nonneg v))).2
  intro i
  change ‖(f i-g i) v‖ ≤ η*‖v‖
  exact ((f i-g i).le_opNorm v).trans (mul_le_mul_of_nonneg_right (he i) (norm_nonneg v))

/-- Simultaneous finite-factor Frechet C1 control in the actual product norm. -/
theorem finite_C1_error {f g : (i : β) → H → F i} {x : H} {η : ℝ}
    (hη : 0 ≤ η) (hf : ∀ i,DifferentiableAt ℝ (f i) x)
    (hg : ∀ i,DifferentiableAt ℝ (g i) x)
    (he : ∀ i,max ‖f i x-g i x‖ ‖fderiv ℝ (f i) x-fderiv ℝ (g i) x‖ ≤ η) :
    DifferentiableAt ℝ (fun y i => f i y) x ∧
      max ‖(fun i => f i x)-(fun i => g i x)‖
        ‖fderiv ℝ (fun y i => f i y) x-fderiv ℝ (fun y i => g i y) x‖ ≤ η := by
  have hdf := hasFDerivAt_pi.2 (fun i => (hf i).hasFDerivAt)
  have hdg := hasFDerivAt_pi.2 (fun i => (hg i).hasFDerivAt)
  refine ⟨hdf.differentiableAt,max_le ?_ ?_⟩
  · exact (pi_norm_le_iff_of_nonneg hη).2 (fun i => (le_max_left _ _).trans (he i))
  · rw [hdf.fderiv,hdg.fderiv]
    exact pi_linear_difference_bound _ _ hη (fun i => (le_max_right _ _).trans (he i))

lemma finite_C1_norm {f : (i : β) → H → F i} {x : H} {η : ℝ}
    (hη : 0 ≤ η) (hf : ∀ i,DifferentiableAt ℝ (f i) x)
    (he : ∀ i,max ‖f i x‖ ‖fderiv ℝ (f i) x‖ ≤ η) :
    DifferentiableAt ℝ (fun y i => f i y) x ∧
      max ‖(fun i => f i x)‖ ‖fderiv ℝ (fun y i => f i y) x‖ ≤ η := by
  have hdf := hasFDerivAt_pi.2 (fun i => (hf i).hasFDerivAt)
  refine ⟨hdf.differentiableAt,max_le ?_ ?_⟩
  · exact (pi_norm_le_iff_of_nonneg hη).2 (fun i => (le_max_left _ _).trans (he i))
  · rw [hdf.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ hη
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hη (norm_nonneg v))).2
    intro i
    exact ((fderiv ℝ (f i) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (he i)) (norm_nonneg v))

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ControlWords
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.instNormedAlgebraRat_solutions
lemma expUnit_inv_val (x : A) : ((expUnit x)⁻¹ : Aˣ).val = NormedSpace.exp (-x) := by
  rw [← Ring.inverse_exp,← expUnit_val,Ring.inverse_unit]

omit [CompleteSpace A] in
lemma adjoint_mul (h k : Aˣ) (X : A) : adjoint (h*k) X=adjoint h (adjoint k X) := by
  simp only [adjoint_apply,mul_inv_rev,Units.val_mul]
  noncomm_ring

omit [CompleteSpace A] in
lemma adjoint_lie (h : Aˣ) (X Y : A) :
    adjoint h ⁅X,Y⁆=⁅adjoint h X,adjoint h Y⁆ := by
  simp only [adjoint_apply,Ring.lie_def,mul_sub,sub_mul,mul_assoc]
  simp only [← mul_assoc (h⁻¹:Aˣ).val (h:A),Units.inv_mul,one_mul]

lemma adjoint_exp_deriv (X Y : A) :
    HasDerivAt (fun t : ℝ => adjoint (expUnit (t • X)) Y) ⁅X,Y⁆ 0 := by
  have hp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const X (0:ℝ)
  have hm : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-X))) (-X) 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const (-X) (0:ℝ)
  convert (hp.mul_const Y).mul hm using 1 <;> first | rfl |
    simp only [adjoint_apply,expUnit_val,expUnit_inv_val,smul_neg,zero_smul,
      NormedSpace.exp_zero,mul_one,one_mul,mul_neg,neg_zero,Ring.lie_def,sub_eq_add_neg] <;> rfl

omit [CompleteSpace A] in
lemma deriv_mem_submodule [FiniteDimensional ℝ A] (S : Submodule ℝ A)
    {f : ℝ → A} {f' : A} {t : ℝ} (hf : HasDerivAt f f' t) (hS : ∀ t,f t ∈ S) : f' ∈ S := by
  apply S.closed_of_finiteDimensional.mem_of_tendsto hf.tendsto_slope
  exact Filter.Eventually.of_forall (fun u => S.smul_mem _ (S.sub_mem (hS u) (hS t)))

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
open NormedSpace Module
variable {A κ : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
attribute [local instance 100] LieRing.ofAssociativeRing

lemma generator_mem_adjointSpan (g : κ → A) (k : κ) : g k ∈ adjointSpan g :=
  Submodule.subset_span ⟨1,(reachable g).one_mem,k,(adjoint_one _).symm⟩

lemma adjoint_mem_adjointSpan (g : κ → A) {h : Aˣ} (hh : h ∈ reachable g)
    {X : A} (hX : X ∈ adjointSpan g) : adjoint h X ∈ adjointSpan g := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,hk,i,rfl⟩ := hx
    exact Submodule.subset_span ⟨h*k,(reachable g).mul_mem hh hk,i,(adjoint_mul h k (g i)).symm⟩
  | zero => rw [map_zero]; exact (adjointSpan g).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (adjointSpan g).add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact (adjointSpan g).smul_mem c hx

lemma generator_lie_adjointSpan [FiniteDimensional ℝ A] (g : κ → A) (k : κ)
    {X : A} (hX : X ∈ adjointSpan g) : ⁅g k,X⁆ ∈ adjointSpan g := by
  apply deriv_mem_submodule (adjointSpan g) (adjoint_exp_deriv (g k) X)
  intro t
  exact adjoint_mem_adjointSpan g
    (Subgroup.subset_closure (Set.mem_range_self (k,t))) hX

omit [CompleteSpace A] in
lemma adjoint_inv_cancel (h : Aˣ) (X : A) : adjoint h (adjoint h⁻¹ X)=X := by
  rw [← adjoint_mul,mul_inv_cancel,adjoint_one]

lemma adjointSpan_lie_mem [FiniteDimensional ℝ A] (g : κ → A)
    {X Y : A} (hX : X ∈ adjointSpan g) (hY : Y ∈ adjointSpan g) :
    ⁅X,Y⁆ ∈ adjointSpan g := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h,hh,k,rfl⟩ := hx
    have hz := adjoint_mem_adjointSpan g ((reachable g).inv_mem hh) hY
    have hb := generator_lie_adjointSpan g k hz
    have hc := adjoint_mem_adjointSpan g hh hb
    rw [adjoint_lie,adjoint_inv_cancel] at hc
    exact hc
  | zero => simpa only [zero_lie] using (adjointSpan g).zero_mem
  | add x y _ _ hx hy => rw [add_lie]; exact (adjointSpan g).add_mem hx hy
  | smul c x _ hx => rw [smul_lie]; exact (adjointSpan g).smul_mem c hx

/-- Differentiating ACTUAL reachable conjugations, in a closed finite
-dimensional span, proves the spanning assertion used for finite words. -/
theorem lieSpan_le_adjointSpan [FiniteDimensional ℝ A] (g : κ → A) :
    (LieSubalgebra.lieSpan ℝ A (Set.range g)).toSubmodule ≤ adjointSpan g := by
  let E : LieSubalgebra ℝ A :=
    { adjointSpan g with lie_mem' := adjointSpan_lie_mem g }
  have h : LieSubalgebra.lieSpan ℝ A (Set.range g) ≤ E := by
    apply LieSubalgebra.lieSpan_le.2
    rintro _ ⟨k,rfl⟩
    exact generator_mem_adjointSpan g k
  exact h

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
variable {A κ : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A finite basis of actual reachable conjugates, as opposed to abstract
iterated brackets or a closure of the reachable subgroup. -/
theorem exists_adjoint_basis [FiniteDimensional ℝ A] (g : κ → A) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (adjointSpan g)),
      ∀ i,∃ (h : Aˣ),h ∈ reachable g ∧ ∃ k,(b i : A)=adjoint h (g k) := by
  classical
  let S : Set A := {x | ∃ h ∈ reachable g,∃ k,x=adjoint h (g k)}
  let inc : S → adjointSpan g := fun x => ⟨x.val,Submodule.subset_span x.property⟩
  have hs : (⊤ : Submodule ℝ (adjointSpan g)) ≤
      Submodule.span ℝ (Set.range inc) := by
    apply le_of_eq
    symm
    apply (Submodule.span_range_subtype_eq_top_iff (adjointSpan g)
      (fun x : S => Submodule.subset_span x.property)).2
    simp only [Subtype.range_coe_subtype,Set.ofPred_mem_eq]
    rfl
  let B := Set.range inc
  let ι : Type _ := ↥((linearIndepOn_empty ℝ (id : adjointSpan g → adjointSpan g)).extend
    (Set.empty_subset B))
  let b : Module.Basis ι ℝ (adjointSpan g) := Module.Basis.ofSpan hs
  let := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,b.reindex e,?_⟩
  intro i
  have hi := Module.Basis.ofSpan_subset hs (Set.mem_range_self (e.symm i))
  obtain ⟨x,hx⟩ := hi
  have heq : ((b.reindex e) i : A)=x.val := by
    simpa only [Module.Basis.reindex_apply,inc,b] using congrArg Subtype.val hx.symm
  rw [heq]
  exact x.property

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
open ContinuousLinearMap NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma strict_deriv_conjugate [FiniteDimensional ℝ A] {d : ℕ}
    (h : Aˣ) (X : A) (i : Fin d) :
    HasStrictFDerivAt (fun t : Fin d → ℝ => adjoint h (NormedSpace.exp (t i • X)))
      ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (adjoint h X)) 0 := by
  have he : HasStrictFDerivAt (fun s : ℝ => NormedSpace.exp (s • X))
      ((1 : ℝ →L[ℝ] ℝ).smulRight X) 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_smul] using
      hasStrictFDerivAt_exp_smul_const (𝕂:=ℝ) X (0:ℝ)
  have hp := he.comp (0 : Fin d → ℝ) (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).hasStrictFDerivAt
  convert (adjoint h).toContinuousLinearMap.hasStrictFDerivAt.comp (0 : Fin d → ℝ) hp using 1 <;>
    ext t <;> simp

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma prod_at_zero {E ι : Type*} [Zero E] (l : List ι) (f : ι → E → A)
    (h0 : ∀ i,f i 0=1) : (l.map (fun i => f i 0)).prod=1 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,List.prod_cons,h0,ih,mul_one]

omit [CompleteSpace A] in
lemma strict_deriv_identity_product {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l : List ι)
    (f : ι → E → A) (f' : ι → E →L[ℝ] A)
    (h0 : ∀ i,f i 0=1) (hf : ∀ i,HasStrictFDerivAt (f i) (f' i) 0) :
    HasStrictFDerivAt (fun t => (l.map (fun i => f i t)).prod)
      (l.map f').sum 0 := by
  induction l with
  | nil => simpa only [List.map_nil,List.prod_nil,List.sum_nil] using hasStrictFDerivAt_const (𝕜:=ℝ) (1:A) (0:E)
  | cons i l ih =>
    convert (hf i).fun_mul' ih using 1
    · ext t
      simp only [List.map_cons,List.prod_cons]
    · rw [h0,prod_at_zero l f h0]
      ext t
      simp [add_comm]

/-- The finite conjugation word has the required exact differential, calculated
in the actual Banach algebra, not postulated as a control hypothesis. -/
theorem conjugate_word_differential [FiniteDimensional ℝ A] {d : ℕ}
    (h : Fin d → Aˣ) (X : Fin d → A) :
    HasStrictFDerivAt
      (fun t : Fin d → ℝ => ((List.finRange d).map
        (fun i => adjoint (h i) (NormedSpace.exp (t i • X i)))).prod)
      (∑ i : Fin d,(ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (adjoint (h i) (X i))) 0 := by
  have he := strict_deriv_identity_product (List.finRange d)
    (fun i (t : Fin d → ℝ) => adjoint (h i) (NormedSpace.exp (t i • X i)))
    (fun i => (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (adjoint (h i) (X i)))
    (by intro i; simp)
    (fun i => strict_deriv_conjugate (h i) (X i) i)
  simpa only [← List.ofFn_eq_map,List.sum_ofFn] using he

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
open ContinuousLinearMap NormedSpace
open scoped ContDiff
variable {A κ : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
@[simp] lemma conjugateWord_zero {d : ℕ} (h : Fin d → Aˣ) (X : Fin d → A) :
    conjugateWord h X 0 = 1 := by
  unfold conjugateWord
  exact prod_at_zero (List.finRange d)
    (fun i (t : Fin d → ℝ) => adjoint (h i) (NormedSpace.exp (t i • X i)))
    (by intro i; simp)

lemma conjugateWord_smooth [FiniteDimensional ℝ A] {d : ℕ}
    (h : Fin d → Aˣ) (X : Fin d → A) : ContDiff ℝ ∞ (conjugateWord h X) := by
  have he : ContDiff ℝ ∞ (NormedSpace.exp : A → A) :=
    contDiff_iff_contDiffAt.2 (fun x => (NormedSpace.exp_analytic (𝕂:=ℝ) x).contDiffAt)
  have hi (i : Fin d) : ContDiff ℝ ∞ (fun t : Fin d → ℝ =>
      adjoint (h i) (NormedSpace.exp (t i • X i))) :=
    (adjoint (h i)).toContinuousLinearMap.contDiff.comp (he.comp ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff.smul contDiff_const))
  unfold conjugateWord
  induction List.finRange d with
  | nil => simpa only [List.map_nil,List.prod_nil] using (contDiff_const (c:=(1:A)))
  | cons i l ih => simpa only [List.map_cons,List.prod_cons] using (hi i).mul ih

/-- The ACTUAL finite word assembled from reachable conjugates has an
invertible differential onto its adjoint span. If Lie generation is full this
is exactly the finite-word submersion at the group identity. -/
theorem exists_word_submersion [FiniteDimensional ℝ A] (g : κ → A) :
    ∃ (d : ℕ) (h : Fin d → Aˣ) (k : Fin d → κ)
      (e : (Fin d → ℝ) ≃L[ℝ] (adjointSpan g)),
      (∀ i,h i ∈ reachable g) ∧
      d=Module.finrank ℝ (adjointSpan g) ∧
      ContDiff ℝ ∞ (conjugateWord h (g ∘ k)) ∧
      HasStrictFDerivAt (conjugateWord h (g ∘ k))
        ((adjointSpan g).subtypeL.comp (e : (Fin d → ℝ) →L[ℝ] (adjointSpan g))) 0 := by
  classical
  obtain ⟨d,b,hb⟩ := exists_adjoint_basis g
  choose h hh k hk using hb
  let e : (Fin d → ℝ) ≃L[ℝ] adjointSpan g := b.equivFun.symm.toContinuousLinearEquiv
  refine ⟨d,h,k,e,hh,?_,conjugateWord_smooth h (g ∘ k),?_⟩
  · simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis b).symm
  · have hd : (adjointSpan g).subtypeL.comp (e : (Fin d → ℝ) →L[ℝ] adjointSpan g) =
        ∑ i : Fin d,(ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight
          (adjoint (h i) (g (k i))) := by
      ext t
      simp only [ContinuousLinearMap.comp_apply,_root_.sum_apply,
        ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply]
      change ↑(b.equivFun.symm t) = ∑ i,t i • adjoint (h i) (g (k i))
      rw [Module.Basis.equivFun_symm_apply]
      simp only [Submodule.coe_sum,Submodule.coe_smul,hk]
    rw [hd]
    exact conjugate_word_differential h (g ∘ k)

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter

namespace HarmonicCounterexample.FiniteControl
variable {A κ : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma expUnit_neg (x : A) : expUnit (-x)=(expUnit x)⁻¹ := by
  apply Units.ext
  simp only [expUnit_val,expUnit_inv_val]

lemma reachable_has_word (g : κ → A) {h : Aˣ} (hh : h ∈ reachable g) :
    ∃ l : List (κ × ℝ), (l.map (fun p => expUnit (p.2 • g p.1))).prod=h := by
  induction hh using Subgroup.closure_induction with
  | mem h hh =>
    obtain ⟨p,rfl⟩ := hh
    exact ⟨[p],by simp⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨m,rfl⟩ := hy
    exact ⟨l++m,by simp⟩
  | inv x _ hx =>
    obtain ⟨l,rfl⟩ := hx
    refine ⟨(l.map (fun p => (p.1,-p.2))).reverse,?_⟩
    rw [List.prod_inv_reverse,List.map_reverse,List.map_map]
    simp only [List.map_map]
    congr 2
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply,neg_smul,expUnit_neg]

end HarmonicCounterexample.FiniteControl

end

noncomputable section
open scoped Topology
open NormedSpace Module Filter
open scoped Topology

namespace HarmonicCounterexample.FiniteControl
open Matrix
open scoped Matrix.Norms.Frobenius ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing
variable {β κ : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)]

lemma adjoint_trace (h : (MatrixProduct ι)ˣ) (X : MatrixProduct ι) (b : β) :
    (adjoint h X b).trace=(X b).trace := by
  change (((h : MatrixProduct ι) b * X b) * ((h⁻¹ : (MatrixProduct ι)ˣ) : MatrixProduct ι) b).trace= _
  rw [Matrix.trace_mul_cycle]
  have hi := congrFun h.inv_val b
  change ((h⁻¹ : (MatrixProduct ι)ˣ) : MatrixProduct ι) b * (h : MatrixProduct ι) b=1 at hi
  rw [hi,Matrix.one_mul]

lemma adjointSpan_eq_tracefree (g : κ → MatrixProduct ι)
    (hg : ∀ k b,(g k b).trace=0)
    (hfull : ∀ X : MatrixProduct ι,(∀ b,(X b).trace=0) →
      X ∈ LieSubalgebra.lieSpan ℝ _ (Set.range g)) :
    adjointSpan g=tracefreeProduct := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro X ⟨h,_,k,rfl⟩
    intro b
    rw [adjoint_trace,hg]
  · intro X hX
    exact lieSpan_le_adjointSpan g (hfull X hX)

/-- A genuine smooth finite control word centered at ANY desired special-linear
product, with an isomorphic derivative onto the right-translated trace-free
space. Every conjugating factor is itself an actual finite control word. -/
theorem sl_target_word_submersion [∀ b,Nontrivial (ι b)]
    (g : κ → MatrixProduct ι) (hg : ∀ k b,(g k b).trace=0)
    (hfull : ∀ X : MatrixProduct ι,(∀ b,(X b).trace=0) →
      X ∈ LieSubalgebra.lieSpan ℝ _ (Set.range g))
    (M : ∀ b,Matrix.SpecialLinearGroup (ι b) ℝ) :
    ∃ (d : ℕ) (h : Fin d → (MatrixProduct ι)ˣ) (k : Fin d → κ)
      (e : (Fin d → ℝ) ≃L[ℝ] (tracefreeProduct (ι:=ι)))
      (targetWord : List (κ × ℝ)),
      (∀ i,∃ l : List (κ × ℝ),(l.map (fun p => expUnit (p.2 • g p.1))).prod=h i) ∧
      (targetWord.map (fun p => expUnit (p.2 • g p.1))).prod=slProductToUnits M ∧
      d=Module.finrank ℝ (tracefreeProduct (ι:=ι)) ∧
      ContDiff ℝ ∞ (fun t => conjugateWord h (g ∘ k) t * (slProductToUnits M : MatrixProduct ι)) ∧
      HasStrictFDerivAt (conjugateWord h (g ∘ k))
        ((tracefreeProduct (ι:=ι)).subtypeL.comp (e : (Fin d → ℝ) →L[ℝ] _)) 0 := by
  have H := exists_word_submersion g
  rw [adjointSpan_eq_tracefree g hg hfull] at H
  obtain ⟨d,h,k,e,hh,hd,hs,he⟩ := H
  obtain ⟨w,hw⟩ := slProduct_has_finite_word g hg hfull M
  exact ⟨d,h,k,e,w,fun i => reachable_has_word g (hh i),hw,hd,hs.mul contDiff_const,he⟩

end HarmonicCounterexample.FiniteControl

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl
open scoped ContDiff
variable {A κ H : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [CompleteSpace A] [NormedAddCommGroup H] [NormedSpace ℝ H] in
lemma parameterWord_append (g : κ → A) (w v : List (κ × (H → ℝ))) (x : H) :
    parameterWord g (w++v) x=parameterWord g w x*parameterWord g v x := by
  simp [parameterWord]

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
lemma constantWord_value (g : κ → A) (w : List (κ × ℝ)) (x : H) :
    parameterWord g (constantWord w) x=
      ((w.map (fun p => expUnit (p.2 • g p.1))).prod : Aˣ) := by
  induction w with
  | nil => simp [parameterWord,constantWord]
  | cons p w ih => simpa only [constantWord,List.map_cons,parameterWord,List.prod_cons,
      Units.val_mul,expUnit_val] using congrArg (fun y : A => NormedSpace.exp (p.2 • g p.1)*y) ih

lemma inverseWord_value (g : κ → A) (w : List (κ × ℝ)) :
    ((inverseWord w).map (fun p => expUnit (p.2 • g p.1))).prod=
      ((w.map (fun p => expUnit (p.2 • g p.1))).prod)⁻¹ := by
  simp only [inverseWord,List.map_map,Function.comp_def,neg_smul,expUnit_neg]
  simp only [List.prod_inv_reverse,List.map_reverse,List.map_map,Function.comp_def]

lemma constantWord_smooth (w : List (κ × ℝ)) :
    ∀ p ∈ constantWord (H:=H) w,ContDiff ℝ ∞ p.2 := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.1 hp
  exact contDiff_const

/-- Flatten reachable conjugations and the target into one fixed finite list.
No abstract exponential controls remain beyond the permitted generators. -/
theorem conjugate_word_flatten {d : ℕ} (g : κ → A)
    (h : Fin d → Aˣ) (k : Fin d → κ) (w : Fin d → List (κ × ℝ))
    (hw : ∀ i,(w i |>.map (fun p => expUnit (p.2 • g p.1))).prod=h i)
    (target : List (κ × ℝ)) (coord : H →L[ℝ] (Fin d → ℝ)) :
    ∃ z : List (κ × (H → ℝ)),
      (∀ p ∈ z,ContDiff ℝ ∞ p.2) ∧
      ∀ x,parameterWord g z x=conjugateWord h (g ∘ k) (coord x)*
        ((target.map (fun p => expUnit (p.2 • g p.1))).prod : Aˣ) := by
  let packet := fun i : Fin d => constantWord (H:=H) (w i) ++
    [(k i,fun x => coord x i)] ++ constantWord (H:=H) (inverseWord (w i))
  have hpacket (i : Fin d) (x : H) : parameterWord g (packet i) x=
      adjoint (h i) (NormedSpace.exp (coord x i • g (k i))) := by
    dsimp only [packet]
    rw [parameterWord_append,parameterWord_append,constantWord_value,constantWord_value,
      inverseWord_value,hw]
    simp only [parameterWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,adjoint_apply]
  have hpacketsmooth (i : Fin d) : ∀ p ∈ packet i,ContDiff ℝ ∞ p.2 := by
    intro p hp
    simp only [packet,List.mem_append,List.mem_singleton] at hp
    rcases hp with (hp|rfl)|hp
    · exact constantWord_smooth _ _ hp
    · exact ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).comp coord).contDiff
    · exact constantWord_smooth _ _ hp
  let z := (List.finRange d).flatMap packet ++ constantWord (H:=H) target
  refine ⟨z,?_,?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp|hp
    · obtain ⟨i,_,hp⟩ := List.mem_flatMap.1 hp
      exact hpacketsmooth i p hp
    · exact constantWord_smooth _ _ hp
  · intro x
    rw [show z=(List.finRange d).flatMap packet ++ constantWord target from rfl,
      parameterWord_append,constantWord_value]
    congr 1
    unfold conjugateWord
    induction List.finRange d with
    | nil => simp [parameterWord]
    | cons i l ih => simp only [List.flatMap_cons,parameterWord_append,List.map_cons,
        List.prod_cons,hpacket,ih,Function.comp_apply]

end HarmonicCounterexample.FiniteControl

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff
variable {A κ H : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma leftWord_reverse_product (X : ℕ → A) (n : ℕ) :
    leftWord X n=((List.ofFn (fun i : Fin n => NormedSpace.exp (X i.val))).reverse).prod := by
  induction n with
  | zero => simp [leftWord]
  | succ n ih =>
    simp only [leftWord,List.ofFn_succ',List.concat_eq_append,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.prod_append,List.prod_cons,List.prod_nil,mul_one,Fin.val_last,Fin.val_castSucc]
    rw [ih]

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
lemma packet_reverse_list (g : κ → A) (w : List (κ × (H → ℝ))) (x : H) :
    LinearODE.flow (fun t => ContinuousLinearMap.mul ℝ A
      (unitPacketCoefficient (fun i : Fin w.reverse.length => (w.reverse.get i).2 x)
        (fun i => g (w.reverse.get i).1) t)) 1 1=parameterWord g w x := by
  rw [actual_packet_endpoint,leftWord_reverse_product]
  have he : (List.ofFn (fun i : Fin w.reverse.length =>
      NormedSpace.exp (extendWord (fun i => (w.reverse.get i).2 x)
        (fun i => g (w.reverse.get i).1) i.val)))=
      w.reverse.map (fun p => NormedSpace.exp (p.2 x • g p.1)) := by
    simp only [extendWord,Fin.isLt,dite_eq_left]
    simpa only [Function.comp_def,List.ofFn_get] using
      (List.map_ofFn (f:=w.reverse.get)
        (g:=fun p : κ × (H → ℝ) => NormedSpace.exp (p.2 x • g p.1))).symm
  rw [he,← List.map_reverse,List.reverse_reverse]
  rfl

/-- The finite SL word is realized by the actual smooth chronological packet,
with a positive number of slots and smooth genuine amplitudes. -/
theorem smooth_packet_of_parameter_word [Nonempty κ] (g : κ → A)
    (w : List (κ × (H → ℝ))) (hw : ∀ p ∈ w,ContDiff ℝ ∞ p.2) :
    ∃ (n : ℕ) (_ : NeZero n) (slot : Fin n → κ) (amps : Fin n → H → ℝ),
      (∀ i,ContDiff ℝ ∞ (amps i)) ∧ ∀ x,
      LinearODE.flow (fun t => ContinuousLinearMap.mul ℝ A
        (unitPacketCoefficient (fun i => amps i x) (fun i => g (slot i)) t)) 1 1=
          parameterWord g w x := by
  classical
  let k₀ : κ := Classical.choice inferInstance
  let z : List (κ × (H → ℝ)) := (k₀,fun _ => (0:ℝ))::w
  refine ⟨z.reverse.length,⟨by simp [z]⟩,fun i => (z.reverse.get i).1,
    fun i => (z.reverse.get i).2,?_,?_⟩
  · intro i
    have hi : z.reverse.get i ∈ z := List.mem_reverse.1 (List.get_mem _ _)
    rcases List.mem_cons.1 hi with hi|hi
    · change ContDiff ℝ ∞ (z.reverse.get i).2
      rw [hi]
      exact contDiff_const
    · exact hw _ hi
  · intro x
    rw [packet_reverse_list]
    simp only [parameterWord,z,List.map_cons,List.prod_cons,zero_smul,NormedSpace.exp_zero,one_mul]

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.Frobenius
open Matrix
open scoped BigOperators Matrix.Norms.Frobenius
variable {β : Type*} {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]

/-- Projection zero is exactly scalarity, with the scalar given explicitly. -/
lemma tracefreeProjection_zero_iff (X : MatrixProduct' (ι:=ι)) :
    tracefreeProjection X=0 ↔ ∀ b,X b=meanTrace X b • 1 := by
  constructor
  · intro h b
    have he := congrFun (congrArg Subtype.val h) b
    exact sub_eq_zero.1 he
  · intro h
    apply Subtype.ext
    funext b
    change X b-meanTrace X b • 1=0
    rw [h b,sub_self]

lemma tracefreeProjection_id : tracefreeProjection (1 : MatrixProduct' (ι:=ι))=0 := by
  apply (tracefreeProjection_zero_iff _).2
  intro b
  have hn : (Fintype.card (ι b):ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [meanTrace,hn]

end HarmonicCounterexample.FiniteControl.Frobenius

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.Frobenius
open Matrix
open scoped BigOperators Matrix.Norms.Frobenius Topology
variable {β : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]

lemma translatedProjection_apply (M : (MatrixProduct' (ι:=ι))ˣ)
    (X : MatrixProduct' (ι:=ι)) :
    translatedProjection M X=tracefreeProjection (X*(↑M⁻¹ : MatrixProduct' (ι:=ι))) := rfl

end HarmonicCounterexample.FiniteControl.Frobenius

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.Frobenius
open Matrix
open scoped BigOperators Matrix.Norms.Frobenius Topology
variable {β : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]

lemma boundedScalarNeighborhood_open (M : (MatrixProduct' (ι:=ι))ˣ) :
    IsOpen (boundedScalarNeighborhood M) ∧ (M : MatrixProduct' (ι:=ι)) ∈ boundedScalarNeighborhood M := by
  have hc (b : β) : Continuous (fun X : MatrixProduct' (ι:=ι) =>
      meanTrace (X*(↑M⁻¹ : MatrixProduct' (ι:=ι))) b) := by
    apply Continuous.div_const
    simp only [Matrix.trace]
    apply continuous_finsetSum
    intro i _
    apply Continuous.matrix_elem
    exact (continuous_apply b).comp (continuous_id.mul continuous_const)
  constructor
  · rw [show boundedScalarNeighborhood M=⋂ b,{X | meanTrace (X*(↑M⁻¹ : MatrixProduct' (ι:=ι))) b ∈ Set.Ioo (1/2:ℝ) (3/2)} by ext X;simp [boundedScalarNeighborhood]]
    exact isOpen_iInter_of_finite fun b => isOpen_Ioo.preimage (hc b)
  · intro b
    rw [Units.mul_inv]
    have hn : (Fintype.card (ι b):ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    norm_num [meanTrace,hn]

lemma bounded_scalar_target {X : MatrixProduct' (ι:=ι)} (M : (MatrixProduct' (ι:=ι))ˣ)
    (hX : translatedProjection M X=0) (hU : X ∈ boundedScalarNeighborhood M) :
    ∀ b,∃ c : ℝ,c ∈ Set.Ioo (1/2:ℝ) (3/2) ∧ X b=c • ((M : MatrixProduct' (ι:=ι)) b) := by
  intro b
  refine ⟨meanTrace (X*(↑M⁻¹ : MatrixProduct' (ι:=ι))) b,hU b,?_⟩
  change tracefreeProjection (X*(↑M⁻¹ : MatrixProduct' (ι:=ι)))=0 at hX
  have he := (tracefreeProjection_zero_iff _).1 hX b
  have h := congrArg (fun A : Matrix (ι b) (ι b) ℝ => A*((M : MatrixProduct' (ι:=ι)) b)) he
  have hi := congrFun M.inv_val b
  change (↑M⁻¹ : MatrixProduct' (ι:=ι)) b*(M : MatrixProduct' (ι:=ι)) b=1 at hi
  simpa only [Pi.mul_apply,Matrix.mul_assoc,hi,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.Frobenius.instNormedAddCommGroupContinuousLinearMapRealIdMatrixProduct'_1
local instance instNormedSpaceRealContinuousLinearMapIdMatrixProduct'_1_r6c02a9_1 : NormedSpace ℝ (E →L[ℝ] MatrixProduct' (ι:=ι)) :=
  ContinuousLinearMap.toNormedSpace
/-- The exact target scalar stays in a fixed compact positive range. This
also supplies the uniform logarithmic scalar bound required for growth. -/
theorem uniform_exact_bounded_scalar_attainment
    (M : (MatrixProduct' (ι:=ι))ˣ) (Φ : E → MatrixProduct' (ι:=ι))
    (Φ' : E → E →L[ℝ] MatrixProduct' (ι:=ι))
    (A : E ≃L[ℝ] tracefreeProduct' (ι:=ι))
    (hΦ : ContinuousAt Φ 0) (hΦ' : ContinuousAt Φ' 0)
    (hvalue : Φ 0=(M : MatrixProduct' (ι:=ι)))
    (hjet : (translatedProjection M).comp (Φ' 0)=A.toContinuousLinearMap) :
    ∃ r ε : ℝ,0 < r ∧ 0 < ε ∧
      ∀ (Ψ : E → MatrixProduct' (ι:=ι)) (Ψ' : E → E →L[ℝ] MatrixProduct' (ι:=ι)),
        (∀ x ∈ Metric.closedBall (0:E) r,HasFDerivAt Ψ (Ψ' x) x) →
        (∀ x ∈ Metric.closedBall (0:E) r,‖Ψ x-Φ x‖ ≤ ε) →
        (∀ x ∈ Metric.closedBall (0:E) r,‖(Ψ' x-Φ' x : E →L[ℝ] MatrixProduct' (ι:=ι))‖ ≤ ε) →
        ∃ x ∈ Metric.closedBall (0:E) r,
          ∀ b,∃ c : ℝ,c ∈ Set.Ioo (1/2:ℝ) (3/2) ∧ Ψ x b=c • ((M : MatrixProduct' (ι:=ι)) b) := by
  let L := A.symm.toContinuousLinearMap.comp (translatedProjection M)
  have hLzero : L (Φ 0)=0 := by
    dsimp [L]
    rw [hvalue,translatedProjection_apply,Units.mul_inv,tracefreeProjection_id,map_zero]
  have hLjet : L.comp (Φ' 0)=(ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap := by
    dsimp [L]
    rw [ContinuousLinearMap.comp_assoc,hjet]
    ext x
    exact A.symm_apply_apply x
  obtain ⟨hU,htgt⟩ := boundedScalarNeighborhood_open M
  obtain ⟨r,ε,hr,hε,hworks⟩ := HarmonicCounterexample.Transmission.uniform_projected_attainment
    Φ Φ' L (ContinuousLinearEquiv.refl ℝ E) hΦ hΦ' hLzero hLjet hU (hvalue ▸ htgt)
  refine ⟨r,ε,hr,hε,fun Ψ Ψ' hd hv hj => ?_⟩
  obtain ⟨x,hx,hxz,hxU⟩ := hworks Ψ Ψ' hd hv hj
  refine ⟨x,hx,bounded_scalar_target M ?_ hxU⟩
  apply A.symm.injective
  change A.symm (translatedProjection M (Ψ x))=A.symm 0
  rw [map_zero]
  exact hxz

end HarmonicCounterexample.FiniteControl.Frobenius

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.Frobenius
open Matrix HarmonicCounterexample.Transmission
open scoped BigOperators Matrix.Norms.Frobenius Topology
variable {β : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nonempty (ι b)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.Frobenius.instNormedAddCommGroupContinuousLinearMapRealIdMatrixProduct'_2
local instance instNormedSpaceRealContinuousLinearMapIdMatrixProduct'_2_r6c02a9_1 : NormedSpace ℝ (E →L[ℝ] MatrixProduct' (ι:=ι)) := ContinuousLinearMap.toNormedSpace
/-- Uniform actual WHOLE-period attainment, after factoring the entire
parameter-independent diagonal leg. The error tolerance is chosen before
K, Q and B, so it does not depend on the incoming history or diagonal
anisotropy. Q and B have genuine Frechet derivatives. -/
theorem whole_period_uniform_attainment
    (M : (MatrixProduct' (ι:=ι))ˣ) (Φ : E → MatrixProduct' (ι:=ι))
    (Φ' : E → E →L[ℝ] MatrixProduct' (ι:=ι))
    (A : E ≃L[ℝ] tracefreeProduct' (ι:=ι))
    (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (hvalue : Φ 0=(M : MatrixProduct' (ι:=ι)))
    (hjet : (translatedProjection M).comp (Φ' 0)=A.toContinuousLinearMap)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ r σ : ℝ,0 < r ∧ 0 < σ ∧
      ∀ (K : MatrixProduct' (ι:=ι)) (Q B : E → MatrixProduct' (ι:=ι))
        (Q' B' : E → E →L[ℝ] MatrixProduct' (ι:=ι)),
        ‖K‖ ≤ K₀ →
        (∀ x ∈ Metric.closedBall (0:E) r,HasFDerivAt Q (Q' x) x) →
        (∀ x ∈ Metric.closedBall (0:E) r,HasFDerivAt B (B' x) x) →
        (∀ x ∈ Metric.closedBall (0:E) r,‖Q x‖ ≤ σ) →
        (∀ x ∈ Metric.closedBall (0:E) r,‖B x-Φ x‖ ≤ σ) →
        (∀ x ∈ Metric.closedBall (0:E) r,‖Q' x‖ ≤ σ) →
        (∀ x ∈ Metric.closedBall (0:E) r,‖(B' x-Φ' x : E →L[ℝ] MatrixProduct' (ι:=ι))‖ ≤ σ) →
        ∃ x ∈ Metric.closedBall (0:E) r,
          ∀ b,∃ c : ℝ,c ∈ Set.Ioo (1/2:ℝ) (3/2) ∧
            wholePeriod K (Q x) (B x) b=c • ((M : MatrixProduct' (ι:=ι)) b) := by
  obtain ⟨r,ε,hr,hε,hworks⟩ := uniform_exact_bounded_scalar_attainment M Φ Φ' A
    hΦ.continuousAt hΦ'.continuousAt hvalue hjet
  obtain ⟨H₀,hH₀⟩ := (isCompact_closedBall (0:E) r).exists_bound_of_continuousOn hΦ.continuousOn
  obtain ⟨H₁,hH₁⟩ := (isCompact_closedBall (0:E) r).exists_bound_of_continuousOn hΦ'.continuousOn
  let V₀ := max H₀ 0
  let V₁ := max H₁ 0
  have hv₀ : 0 ≤ V₀ := le_max_right _ _
  have hv₁ : 0 ≤ V₁ := le_max_right _ _
  let N := 1+K₀*(V₁+1)+K₀*(V₀+1)
  have hN : 0 < N := by dsimp [N] <;> positivity
  let σ := min 1 (ε/N)
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos hε hN)
  have hσ₁ : σ ≤ 1 := min_le_left _ _
  have hσε : σ*N ≤ ε := (le_div_iff₀ hN).1 (min_le_right _ _)
  refine ⟨r,σ,hr,hσ,?_⟩
  intro K Q B Q' B' hK hdQ hdB hQ hB hQ' hB'
  apply hworks (fun x => wholePeriod K (Q x) (B x)) (fun x => wholePeriodJet K (Q x) (B x) (Q' x) (B' x))
  · intro x hx
    exact wholePeriod_hasFDerivAt K (hdQ x hx) (hdB x hx)
  · intro x hx
    have hb0 : ‖Φ x‖ ≤ V₀ := (hH₀ x hx).trans (le_max_left _ _)
    have hh := wholePeriod_value_error hK (hQ x hx) (hB x hx) hb0
    have hks : 0 ≤ K₀*σ := mul_nonneg hK₀ hσ.le
    have he : K₀*σ*(V₀+σ) ≤ K₀*σ*(V₀+1) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hσ₁ V₀) hks
    have hextra : 0 ≤ σ*(K₀*(V₁+1)) := by positivity
    apply hh.trans
    apply le_trans _ hσε
    dsimp [N]
    nlinarith
  · intro x hx
    have hb0 : ‖Φ x‖ ≤ V₀ := (hH₀ x hx).trans (le_max_left _ _)
    have hb1 : ‖Φ' x‖ ≤ V₁ := (hH₁ x hx).trans (le_max_left _ _)
    have hh := wholePeriod_jet_error hK (hQ x hx) (hB x hx) hb0 (hQ' x hx) (hB' x hx) hb1
    have hks : 0 ≤ K₀*σ := mul_nonneg hK₀ hσ.le
    have he0 : K₀*σ*(V₀+σ) ≤ K₀*σ*(V₀+1) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hσ₁ V₀) hks
    have he1 : K₀*σ*(V₁+σ) ≤ K₀*σ*(V₁+1) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hσ₁ V₁) hks
    apply hh.trans
    apply le_trans _ hσε
    dsimp [N]
    nlinarith

end HarmonicCounterexample.FiniteControl.Frobenius

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl
open SmoothWord Frobenius
open scoped ContDiff Matrix.Norms.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing
variable {β κ : Type*} [Fintype β] [Nonempty κ] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]

/-- The actual smooth chronological finite control packet centered at the exact
SL target, with a genuine invertible projected derivative. The parameter norm
is Euclidean, the same norm used by the uniform physical estimates. -/
theorem smooth_SL_packet_submersion (g : κ → MatrixProduct ι)
    (hg : ∀ k b,(g k b).trace=0)
    (hfull : ∀ X : MatrixProduct ι,(∀ b,(X b).trace=0) →
      X ∈ LieSubalgebra.lieSpan ℝ _ (Set.range g))
    (M : ∀ b,Matrix.SpecialLinearGroup (ι b) ℝ) :
    ∃ (d n : ℕ) (_ : NeZero n) (slot : Fin n → κ)
      (amps : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] tracefreeProduct' (ι:=ι)),
      (∀ j,ContDiff ℝ ∞ (amps j)) ∧
      let Φ := fun x => LinearODE.flow (fun t => ContinuousLinearMap.mul ℝ (MatrixProduct ι)
        (unitPacketCoefficient (fun j => amps j x) (g ∘ slot) t)) 1 1
      ContDiff ℝ ∞ Φ ∧ Φ 0=(slProductToUnits M : MatrixProduct ι) ∧
      (translatedProjection (slProductToUnits M)).comp (fderiv ℝ Φ 0)=A.toContinuousLinearMap := by
  classical
  obtain ⟨d,h,k,e,target,hh,htarget,hd,hs,hjet⟩ := sl_target_word_submersion g hg hfull M
  choose w hw using hh
  let coord := EuclideanSpace.equiv (Fin d) ℝ
  obtain ⟨z,hzs,hz⟩ := conjugate_word_flatten g h k w hw target coord.toContinuousLinearMap
  obtain ⟨n,hn,slot,amps,ha,hpacket⟩ := smooth_packet_of_parameter_word g z hzs
  let Φ := fun x => LinearODE.flow (fun t => ContinuousLinearMap.mul ℝ (MatrixProduct ι)
    (unitPacketCoefficient (fun j => amps j x) (g ∘ slot) t)) 1 1
  have hΦ (x : EuclideanSpace ℝ (Fin d)) : Φ x=
      conjugateWord h (g ∘ k) (coord x)*(slProductToUnits M : MatrixProduct ι) := by
    rw [show Φ x=parameterWord g z x from hpacket x,hz,htarget]
    rfl
  have hΦs : ContDiff ℝ ∞ Φ := actual_packet_contDiff amps (g ∘ slot) ha
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] tracefreeProduct' (ι:=ι) := coord.trans e
  refine ⟨d,n,hn,slot,amps,A,ha,hΦs,?_,?_⟩
  · change Φ 0=_
    rw [hΦ,map_zero,conjugateWord_zero,one_mul]
  · have hc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => conjugateWord h (g ∘ k) (coord x))
        (((tracefreeProduct (ι:=ι)).subtypeL.comp e.toContinuousLinearMap).comp coord.toContinuousLinearMap) 0 := by
      have hj := hjet.hasFDerivAt.comp (0:EuclideanSpace ℝ (Fin d)) coord.hasFDerivAt
      convert! hj using 1
      all_goals try with_reducible_and_instances rfl
    have hj := hc.mul_const' (slProductToUnits M : MatrixProduct ι)
    have heq : Φ=(fun x : EuclideanSpace ℝ (Fin d) => conjugateWord h (g ∘ k) (coord x)*
        (slProductToUnits M : MatrixProduct ι)) := funext hΦ
    let J := ((ContinuousLinearMap.mul ℝ (MatrixProduct ι)).flip (slProductToUnits M : MatrixProduct ι)).comp
      (((tracefreeProduct (ι:=ι)).subtypeL.comp e.toContinuousLinearMap).comp coord.toContinuousLinearMap)
    have hdΦ : HasFDerivAt Φ J 0 := by
      rw [heq]
      convert! hj using 1
      all_goals try with_reducible_and_instances rfl
    change (translatedProjection (slProductToUnits M)).comp (fderiv ℝ Φ 0)=A.toContinuousLinearMap
    have hdf : fderiv ℝ Φ (0 : EuclideanSpace ℝ (Fin d)) = J := by
      convert! hdΦ.fderiv using 1
      all_goals try with_reducible_and_instances rfl
    rw [hdf]
    apply ContinuousLinearMap.ext
    intro x
    simp only [J]
    change tracefreeProjection ((e (coord x) : MatrixProduct ι)*
      (slProductToUnits M : MatrixProduct ι)*(↑(slProductToUnits M)⁻¹ : MatrixProduct ι))=A x
    rw [mul_assoc,Units.mul_inv,mul_one]
    exact tracefreeProjection_subtype (A x)

end HarmonicCounterexample.FiniteControl

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PulseSystem
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.LinearODE
open scoped BigOperators Matrix.Norms.Frobenius

lemma finite_positive_thresholds {β : Type*} [Fintype β] [Nonempty β]
    (t ρ C : β → ℝ) (hρ : ∀ b,0 < ρ b) :
    ∃ T R H : ℝ,1 ≤ T ∧ 0 < R ∧ 1 ≤ H ∧
      (∀ b,t b ≤ T) ∧ (∀ b,R ≤ ρ b) ∧ (∀ b,C b ≤ H) := by
  classical
  obtain ⟨T,hT⟩ := Finite.exists_le t
  obtain ⟨H,hH⟩ := Finite.exists_le C
  refine ⟨max 1 T,Finset.univ.inf' Finset.univ_nonempty ρ,max 1 H,
    le_max_left _ _,?_,le_max_left _ _,fun b => (hT b).trans (le_max_right _ _),
    fun b => Finset.inf'_le ρ (Finset.mem_univ b),fun b => (hH b).trans (le_max_right _ _)⟩
  exact (Finset.lt_inf'_iff _).2 (fun b _ => hρ b)

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.SmoothWord
open HarmonicCounterexample.LinearODE
open scoped Matrix.Norms.Frobenius
variable {β : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)]

lemma exp_apply (X : MatrixProduct ι) (b : β) :
    (NormedSpace.exp X) b=NormedSpace.exp (X b) := by
  exact NormedSpace.map_exp (Pi.evalAlgHom ℝ (fun b => Matrix (ι b) (ι b) ℝ) b)
    (continuous_apply b) X

lemma leftWord_apply (X : ℕ → MatrixProduct ι) (n : ℕ) (b : β) :
    leftWord X n b=leftWord (fun j => X j b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (NormedSpace.exp (X n)) b*leftWord X n b=_
    rw [exp_apply,ih]
    rfl

/-- The actual product packet has exactly the actual block packet as each
factor; no norm or ODE product convention is changed in the assembly. -/
lemma actual_packet_apply {n : ℕ} (a : Fin n → ℝ) (X : Fin n → MatrixProduct ι) (b : β) :
    (flow (fun t => ContinuousLinearMap.mul ℝ (MatrixProduct ι)
      (unitPacketCoefficient a X t)) 1 1) b=
    flow (fun t => ContinuousLinearMap.mul ℝ (Matrix (ι b) (ι b) ℝ)
      (unitPacketCoefficient a (fun j => X j b) t)) 1 1 := by
  rw [actual_packet_endpoint,actual_packet_endpoint,leftWord_apply]
  congr 1
  funext j
  by_cases hj : j < n
  · simp only [extendWord,dite_eq_left hj,Pi.smul_apply]
  · simp only [extendWord,dite_eq_right hj,Pi.zero_apply]

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ H κ : Type*} [Fintype ξ] [Nonempty ξ]
  {E : ξ → Type*} {ι : ξ → Type*} {n : ℕ} [NeZero n]
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype κ]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_31
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_31
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrixProduct
local instance instNormedSpaceRealContinuousLinearMapIdMatrixProduct_r6c02a9_1 : NormedSpace ℝ (H →L[ℝ] MatrixProduct ι) := ContinuousLinearMap.toNormedSpace
/-- All retained blocks are controlled simultaneously, using one parameter ball
and thresholds chosen before ANY incoming histories. Both value and outgoing
slope below are the actual center-regular physical solutions. -/
theorem compact_simultaneous_physical_C1 (basis : ∀ b,OrthonormalBasis (ι b) ℝ (E b))
    (hbasis : OrthonormalBasis κ ℝ H) {K : Set H} (hK : IsCompact K)
    (r p₀ γ M : ℝ) (B β θ : ξ → ℝ) (D : ∀ b,Fin n → E b →L[ℝ] E b)
    (hD : ∀ b j v,inner ℝ v (D b j v) ≤ 0)
    (hBD : ∀ b j v,-(B b*‖v‖^2) ≤ inner ℝ v (D b j v))
    (hM : 0 ≤ M) (hB : ∀ b,0 ≤ B b) (hθ : ∀ b,0 < θ b) (hγ : 0 < γ)
    (hden : ∀ b,p₀+2*θ b ≠ 0) (hroot : ∀ b,β b*B b-p₀*θ b-θ b^2=0)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ ρ C : ℝ,1 ≤ T₀ ∧ 0 < ρ ∧ 1 ≤ C ∧ ∀ T ≥ T₀,
      ∀ (history : ∀ b,ℝ → E b →L[ℝ] E b) (α drift : ℝ → ℝ)
        (MH : ξ → ℝ) (Mb : ℝ) (l : ξ → ℝ) (B₀ a δ ε : ℝ) (S : Set H),
      IsOpen S → IsPreconnected S → S ⊆ K →
      (∀ b,ContDiff ℝ ∞ (history b)) → ContDiff ℝ ∞ α → Continuous drift →
      (∀ b,0 ≤ MH b) → 0 ≤ Mb → (∀ t,|α t| ≤ M) → (∀ t,0 ≤ α t) →
      (∀ t,|drift t| ≤ Mb) → (∀ b t,‖history b t‖ ≤ MH b) →
      (∀ b t v,0 ≤ inner ℝ v (history b t v)) →
      (∀ b,∀ t ∈ Icc a (a+T),history b t=α t • (B b • (1:E b →L[ℝ] E b))) →
      (∀ b,0 < l b) → (∀ b,∀ t ≤ 0,∀ v,history b t v=(l b*(l b+B₀)) • v) →
      (∀ t ≤ 0,drift t=B₀) → 0 ≤ a → 0 ≤ δ → 0 ≤ ε →
      (∀ b,∀ t ∈ Icc a (a+T),|α t-β b| ≤ δ) →
      (∀ t ∈ Icc a (a+T),|drift t-p₀| ≤ δ) →
      (∀ t ∈ Icc a (a+T),γ ≤ drift t) → δ+T⁻¹+ε ≤ ρ →
      (∀ b,‖orthogonalMatrix (basis b) (slope (history b) drift (l b) a)-θ b • (1:Matrix (ι b) (ι b) ℝ)‖ ≤ ε) →
      let A := fun b x => insertWord (history b) α r (B b • (1:E b →L[ℝ] E b)) (D b) (fun j => amps j x) a T
      let v := fun b t => scalarBaseline (fun s => α (a+s)*B b) (fun s => drift (a+s)) (θ b) (max 0 (t-a))
      let W := fun x b => orthogonalMatrix (basis b) (flow (fun t => ContinuousLinearMap.mul ℝ (E b →L[ℝ] E b)
        (unitPacketCoefficient (fun j => amps j x) (fun j => bergerSlowGenerator r (B b) (β b) p₀ (θ b) 1 (D b j)) t)) 1 1)
      let Y := fun x b => orthogonalMatrix (basis b) (Real.exp (-(∫ t in a..a+T,v b t)) •
        (operatorValue (A b x) drift (l b) (a+T)*Ring.inverse (operatorValue (A b x) drift (l b) a)))
      let Q := fun x b => orthogonalMatrix (basis b) (slope (A b x) drift (l b) (a+T))-θ b • (1:Matrix (ι b) (ι b) ℝ)
      ∀ x ∈ S,DifferentiableAt ℝ Y x ∧ DifferentiableAt ℝ Q x ∧
        max (max ‖Y x-W x‖ ‖fderiv ℝ Y x-fderiv ℝ W x‖)
          (max ‖Q x‖ ‖fderiv ℝ Q x‖) ≤ C*(δ+T⁻¹+ε) := by
  classical
  choose ts rs cs hts hrs hcs works using fun b => compact_inserted_matrix_C1
    (basis b) hbasis hK r (B b) (β b) p₀ (θ b) γ M (D b) (hD b) (hBD b)
    hM (hB b) (hθ b) hγ (hden b) (hroot b) amps amps' ha hc hd
  obtain ⟨T₀,ρ,C,hT₀,hρ,hC,ht,hρs,hCs⟩ := finite_positive_thresholds ts rs cs hrs
  refine ⟨T₀,ρ,C,hT₀,hρ,hC,?_⟩
  intro T hT history α drift MH Mb l B₀ a δ ε S hS hSc hSK hh hα hb hMH hMb hnα hαpos hnb
    hnH hHpos hround hl hcenter hbcenter ha₀ hδ hε hαclose hbclose hγb hsmall hin
  dsimp only
  intro x hx
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hT)
  have herr : 0 ≤ δ+T⁻¹+ε := by positivity
  have hprod : 0 ≤ C*(δ+T⁻¹+ε) := mul_nonneg (by linarith) herr
  have hlocal (b : ξ) := works b T ((ht b).trans hT) (history b) α drift (MH b) Mb (l b) B₀ a δ ε S
    hS hSc hSK (hh b) hα hb (hMH b) hMb hnα hαpos hnb (hnH b) (hHpos b) (hround b)
    (hl b) (hcenter b) hbcenter ha₀ hδ hε (hαclose b) hbclose hγb (hsmall.trans (hρs b)) (hin b) x hx
  have hm (b : ξ) : cs b*(δ+T⁻¹+ε) ≤ C*(δ+T⁻¹+ε) := mul_le_mul_of_nonneg_right (hCs b) herr
  have hv := finite_C1_error hprod (fun b => (hlocal b).1)
    (fun b => (orthogonalMatrix (basis b)).differentiableAt.comp x
      (actual_packet_differentiableAt amps
        (fun j => bergerSlowGenerator r (B b) (β b) p₀ (θ b) 1 (D b j))
        (fun j => (ha x (hSK hx) j).differentiableAt)))
    (fun b => ((le_max_left _ _).trans (hlocal b).2.2).trans (hm b))
  have hq := finite_C1_norm hprod (fun b => (hlocal b).2.1)
    (fun b => ((le_max_right _ _).trans (hlocal b).2.2).trans (hm b))
  exact ⟨hv.1,hq.1,max_le hv.2 hq.2⟩

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set
open scoped ContDiff BigOperators Matrix.Norms.Frobenius

/-- Restart of an actual scalar second-order equation on a diagonal leg. -/
theorem scalar_restart_on {A b f g : ℝ → ℝ} {c d MA Mb : ℝ}
    (hA : Continuous A) (hb : Continuous b) (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnA : ∀ t,|A t| ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (hfc : ContinuousOn f (Icc c d)) (hgc : ContinuousOn g (Icc c d))
    (hf : ∀ t ∈ Ico c d,HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Ico c d,HasDerivAt g (A t*f t-b t*g t) t) :
    ∀ t ∈ Icc c d,f t=
      scalarU (fun s => A (c+s)) (fun s => b (c+s)) (t-c)*f c+
      scalarV (fun s => A (c+s)) (fun s => b (c+s)) (t-c)*g c := by
  let Ac := fun s => A (c+s)
  let bc := fun s => b (c+s)
  have hAc : Continuous Ac := hA.comp (continuous_const.add continuous_id)
  have hbc : Continuous bc := hb.comp (continuous_const.add continuous_id)
  have hnAc : ∀ s,|Ac s| ≤ MA := fun s => hnA _
  have hnbc : ∀ s,|bc s| ≤ Mb := fun s => hnb _
  let F := fun t => (f t,g t)
  let G := fun t => scalarPhase Ac bc (f c) (g c) (t-c)
  let C := block (fun t => ContinuousLinearMap.mul ℝ ℝ (A t)) b
  have hCb : ∀ t,‖C t‖ ≤ 1+MA+Mb := block_bound hMA hMb
    (fun t => (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℝ _).trans (by simpa using hnA t)) hnb
  have hdG (t : ℝ) : HasDerivAt G (C t (G t)) t := by
    have hct : c+(t-c)=t := by ring
    have hh := (scalarPhase_deriv hAc hbc hMA hMb hnAc hnbc (f c) (g c) (t-c)).scomp t
      ((hasDerivAt_id t).sub_const c)
    simpa only [Function.comp_def,id_eq,one_smul,Ac,bc,add_sub_cancel_left,
      G,C,block_apply,ContinuousLinearMap.mul_apply',hct,smul_eq_mul] using hh
  have he := solution_unique_on_Icc (show 0 ≤ 1+MA+Mb by positivity)
    (fun t _ => hCb t) (hfc.prodMk hgc)
    ((continuous_iff_continuousAt.2 (fun t => (hdG t).continuousAt)).continuousOn)
    (fun t ht => by simpa only [F,C,block_apply,ContinuousLinearMap.mul_apply',smul_eq_mul] using (hf t ht).prodMk (hg t ht))
    (fun t _ => hdG t) (by simp only [G,sub_self,scalarPhase_init])
  intro t ht
  have ht' := congrArg Prod.fst (he ht)
  change f t=(scalarPhase Ac bc (f c) (g c) (t-c)).1 at ht'
  rw [scalarPhase_linear hAc hbc hMA hMb hnAc hnbc] at ht'
  simpa only [mul_comm] using ht'

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set
open scoped BigOperators Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual entrywise diagonal propagation, retaining both incoming value and
velocity. No incoming stable eigenspace is imposed. -/
theorem matrix_diagonal_restart {lam : ι → ℝ → ℝ} {b : ℝ → ℝ}
    {F G : ℝ → Matrix ι ι ℝ} {c d Mb : ℝ} (MA : ι → ℝ)
    (hlam : ∀ i,Continuous (lam i)) (hb : Continuous b)
    (hMA : ∀ i,0 ≤ MA i) (hMb : 0 ≤ Mb)
    (hnlam : ∀ i t,|lam i t| ≤ MA i) (hnb : ∀ t,|b t| ≤ Mb)
    (hF : ContinuousOn F (Icc c d)) (hG : ContinuousOn G (Icc c d))
    (hdF : ∀ t ∈ Ico c d,HasDerivAt F (G t) t)
    (hdG : ∀ t ∈ Ico c d,HasDerivAt G
      (Matrix.diagonal (fun i => lam i t)*F t-b t • G t) t) :
    ∀ t ∈ Icc c d,F t=
      Matrix.diagonal (fun i => scalarU (fun s => lam i (c+s)) (fun s => b (c+s)) (t-c))*F c+
      Matrix.diagonal (fun i => scalarV (fun s => lam i (c+s)) (fun s => b (c+s)) (t-c))*G c := by
  intro t ht
  ext i j
  have hf (s : ℝ) (hs : s ∈ Ico c d) : HasDerivAt (fun u => F u i j) (G s i j) s :=
    (matrixEntry i j).hasFDerivAt.comp_hasDerivAt s (hdF s hs)
  have hg (s : ℝ) (hs : s ∈ Ico c d) : HasDerivAt (fun u => G u i j)
      (lam i s*F s i j-b s*G s i j) s := by
    have hh := (matrixEntry i j).hasFDerivAt.comp_hasDerivAt s (hdG s hs)
    change HasDerivAt (fun u => G u i j)
      ((Matrix.diagonal (fun i => lam i s)*F s-b s • G s) i j) s at hh
    simpa only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.smul_apply,
      smul_eq_mul] using hh
  have he := scalar_restart_on (hlam i) hb (hMA i) hMb (hnlam i) hnb
    ((matrixEntry i j).continuous.comp_continuousOn hF)
    ((matrixEntry i j).continuous.comp_continuousOn hG) hf hg t ht
  change F t i j=scalarU (fun s => lam i (c+s)) (fun s => b (c+s)) (t-c)*F c i j+
    scalarV (fun s => lam i (c+s)) (fun s => b (c+s)) (t-c)*G c i j at he
  simpa only [Matrix.add_apply,Matrix.diagonal_mul] using he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The complete prescribed diagonal leg for the actual center-regular value
fundamental matrix, not for a model first-order propagator. -/
theorem actual_diagonal_restart (basis : OrthonormalBasis ι ℝ E)
    {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {lam : ι → ℝ → ℝ}
    {MA Mb c d : ℝ} (N : ι → ℝ) (l : ℝ)
    (hA : Continuous A) (hb : Continuous b) (hlam : ∀ i,Continuous (lam i))
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb) (hN : ∀ i,0 ≤ N i)
    (hnA : ∀ t,‖A t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb) (hnlam : ∀ i t,|lam i t| ≤ N i)
    (hdiag : ∀ t ∈ Ico c d,orthogonalMatrix basis (A t)=Matrix.diagonal (fun i => lam i t)) :
    ∀ t ∈ Icc c d,orthogonalMatrix basis (operatorValue A b l t)=
      Matrix.diagonal (fun i => scalarU (fun s => lam i (c+s)) (fun s => b (c+s)) (t-c))*
        orthogonalMatrix basis (operatorValue A b l c)+
      Matrix.diagonal (fun i => scalarV (fun s => lam i (c+s)) (fun s => b (c+s)) (t-c))*
        orthogonalMatrix basis (operatorVelocity A b l c) := by
  have hf (t : ℝ) := orthogonalMatrix_hasDerivAt basis (operatorValue_deriv hA hb hMA hMb hnA hnb l t)
  have hg (t : ℝ) := orthogonalMatrix_hasDerivAt basis (operatorVelocity_deriv hA hb hMA hMb hnA hnb l t)
  apply matrix_diagonal_restart N hlam hb hN hMb hnlam hnb
    ((continuous_iff_continuousAt.2 (fun t => (hf t).continuousAt)).continuousOn)
    ((continuous_iff_continuousAt.2 (fun t => (hg t).continuousAt)).continuousOn)
    (fun t _ => hf t)
  intro t ht
  simpa only [map_sub,map_smul,orthogonalMatrix_mul,hdiag t ht] using hg t

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open scoped Matrix.Norms.Frobenius BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdForallMatrix_solutions
local instance instNormedSpaceRealContinuousLinearMapIdForallMatrix_solutions_r6c02a9_1 : NormedSpace ℝ ((ι → ℝ) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
/-- Exact normalization of a positive scalar diagonal leg, with a bound
independent of its length and anisotropy. -/
theorem diagonal_leg_normalizer (u v : ι → ℝ) {θ : ℝ}
    (hu : ∀ i,1 ≤ u i) (hv : ∀ i,0 ≤ v i) (hθ : 0 < θ) :
    ∃ D : (Matrix ι ι ℝ)ˣ,
      (D:Matrix ι ι ℝ)=Matrix.diagonal u+θ • Matrix.diagonal v ∧
      (∀ i,0 < (D:Matrix ι ι ℝ) i i) ∧
      ‖(↑D⁻¹:Matrix ι ι ℝ)*Matrix.diagonal v‖ ≤ ‖diagonalL (ι:=ι)‖*θ⁻¹ := by
  classical
  let d := fun i => u i+θ*v i
  have hd (i : ι) : 0 < d i := by
    have := hu i
    have := mul_nonneg hθ.le (hv i)
    dsimp [d]
    linarith
  let D : (Matrix ι ι ℝ)ˣ :=
    { val := Matrix.diagonal d
      inv := Matrix.diagonal (fun i => (d i)⁻¹)
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        simp only [mul_inv_cancel₀ (hd _).ne']
        exact Matrix.diagonal_one
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        simp only [inv_mul_cancel₀ (hd _).ne']
        exact Matrix.diagonal_one }
  refine ⟨D,?_,?_,?_⟩
  · change Matrix.diagonal d=_
    simp only [d,← Matrix.diagonal_smul,← Matrix.diagonal_add]
    rfl
  · intro i
    simpa only [D,Units.val_mk,Matrix.diagonal_apply_eq] using hd i
  · let k := fun i => v i/d i
    have hkn : ∀ i,|k i| ≤ θ⁻¹ := by
      intro i
      have hk0 : 0 ≤ k i := div_nonneg (hv i) (hd i).le
      rw [abs_of_nonneg hk0]
      apply (div_le_iff₀ (hd i)).2
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hθ).2
      dsimp [d]
      have := hu i
      nlinarith
    have hk : ‖k‖ ≤ θ⁻¹ := (pi_norm_le_iff_of_nonneg (inv_nonneg.2 hθ.le)).2 hkn
    have he : (↑D⁻¹:Matrix ι ι ℝ)*Matrix.diagonal v=diagonalL k := by
      change Matrix.diagonal (fun i => (d i)⁻¹)*Matrix.diagonal v=Matrix.diagonal k
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      change (d i)⁻¹*v i=v i/d i
      rw [div_eq_mul_inv,mul_comm]
    rw [he]
    exact ((diagonalL (ι:=ι)).le_opNorm k).trans
      (mul_le_mul_of_nonneg_left hk (norm_nonneg _))

/-- The normalizer belongs to the ACTUAL scalar propagation columns, not
freely chosen diagonal data. -/
theorem actual_diagonal_normalizer {A : ι → ℝ → ℝ} {p : ℝ → ℝ}
    (hA : ∀ i,Continuous (A i)) (hp : Continuous p)
    (MA : ι → ℝ) {Mp t θ : ℝ} (hMA : ∀ i,0 ≤ MA i) (hMp : 0 ≤ Mp)
    (hAn : ∀ i s,|A i s| ≤ MA i) (hpn : ∀ s,|p s| ≤ Mp)
    (hAp : ∀ i s,0 ≤ s → 0 ≤ A i s) (ht : 0 ≤ t) (hθ : 0 < θ) :
    ∃ D : (Matrix ι ι ℝ)ˣ,
      (D:Matrix ι ι ℝ)=Matrix.diagonal (fun i => scalarU (A i) p t)+
        θ • Matrix.diagonal (fun i => scalarV (A i) p t) ∧
      (∀ i,0 < (D:Matrix ι ι ℝ) i i) ∧
      ‖(↑D⁻¹:Matrix ι ι ℝ)*Matrix.diagonal (fun i => scalarV (A i) p t)‖ ≤
        ‖diagonalL (ι:=ι)‖*θ⁻¹ := by
  apply diagonal_leg_normalizer _ _ (fun i => ?_) (fun i => ?_) hθ
  · exact (actual_scalar_leg_nonnegative (hA i) hp (hMA i) hMp (hAn i) hpn (hAp i) ht).1
  · exact (actual_scalar_leg_nonnegative (hA i) hp (hMA i) hMp (hAn i) hpn (hAp i) ht).2

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_GlobalControl
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

lemma weighted_slope_gap_deriv {A S : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) {C t : ℝ} (hS : (S t).IsSymmetric)
    (hD : HasDerivAt S (A t-b t • S t-S t*S t) t) (v : E) :
    HasDerivAt (fun s => integratingWeight (fun s => 2*C+b s) s * ⟪v,C • v-S s v⟫_ℝ)
      (integratingWeight (fun s => 2*C+b s) t *
        (‖C • v-S t v‖^2+(C^2+b t*C)*‖v‖^2-⟪v,A t v⟫_ℝ)) t := by
  have hv : HasDerivAt (fun s => C • v-S s v)
      (-(A t v-b t • S t v-S t (S t v))) t := by
    simpa only [map_zero,add_zero,sub_apply,smul_apply,mul_apply_eq_comp,zero_sub] using
      (hasDerivAt_const t (C • v)).fun_sub (hD.clm_apply (hasDerivAt_const t v))
  have hd := (integratingWeight_deriv (b := fun s => 2*C+b s) (continuous_const.add hb) t).fun_mul
    ((hasDerivAt_const t v).inner ℝ hv)
  have hs : ⟪v,S t (S t v)⟫_ℝ = ‖S t v‖^2 := by
    calc
      ⟪v,S t (S t v)⟫_ℝ = ⟪S t v,S t v⟫_ℝ := (hS v (S t v)).symm
      _ = ‖S t v‖^2 := real_inner_self_eq_norm_sq _
  have hn : ‖C • v-S t v‖^2 = C^2*‖v‖^2-2*C*⟪v,S t v⟫_ℝ+‖S t v‖^2 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left]
    ring
  convert hd using 1 <;> first | rfl |
    (simp only [inner_zero_left,inner_neg_right,inner_sub_right,
      inner_smul_right,real_inner_self_eq_norm_sq,hs,hn] <;> ring)

lemma riccati_quadratic_upper {A S : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) {C l MA Mb : ℝ} (hC : 0 ≤ C) (hlC : l ≤ C)
    (hbnd : ∀ t, |b t| ≤ Mb) (hCbound : MA ≤ C^2-Mb*C)
    (hAbnd : ∀ t v, ⟪v,A t v⟫_ℝ ≤ MA*‖v‖^2)
    (hS : ∀ t, 0 ≤ t → (S t).IsSymmetric)
    (hD : ∀ t, 0 ≤ t → HasDerivAt S (A t-b t • S t-S t*S t) t)
    (hi : S 0 = l • (1 : E →L[ℝ] E)) {t : ℝ} (ht : 0 ≤ t) (v : E) :
    ⟪v,S t v⟫_ℝ ≤ C*‖v‖^2 := by
  let F (s : ℝ) := integratingWeight (fun s => 2*C+b s) s * ⟪v,C • v-S s v⟫_ℝ
  have hnonneg (s : ℝ) : 0 ≤ ‖C • v-S s v‖^2+(C^2+b s*C)*‖v‖^2-⟪v,A s v⟫_ℝ := by
    have hb0 : -Mb ≤ b s := (abs_le.1 (hbnd s)).1
    have hcoef : MA ≤ C^2+b s*C := by
      nlinarith [mul_le_mul_of_nonneg_right hb0 hC]
    have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖v‖)
    have := hAbnd s v
    nlinarith [sq_nonneg ‖C • v-S s v‖]
  have hmono : MonotoneOn F (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro s hs
      exact (weighted_slope_gap_deriv hb (hS s hs) (hD s hs) v).continuousAt.continuousWithinAt
    · intro s hs
      exact (weighted_slope_gap_deriv hb (hS s (interior_subset hs))
        (hD s (interior_subset hs)) v).hasDerivWithinAt
    · intro s _
      exact mul_nonneg (integratingWeight_pos _ _).le (hnonneg s)
  have hzero : 0 ≤ F 0 := by
    simp only [F,hi,integratingWeight_initial,one_mul,smul_apply,one_apply_eq_self,
      inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v‖]
  have hpos : 0 ≤ F t := hzero.trans (hmono (by simp : (0:ℝ) ∈ Set.Ici (0:ℝ)) ht ht)
  have hiq : 0 ≤ ⟪v,C • v-S t v⟫_ℝ :=
    (mul_nonneg_iff_of_pos_left (integratingWeight_pos _ _)).1 hpos
  simpa only [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,sub_nonneg] using hiq

lemma symmetric_norm_bound {S : E →L[ℝ] E} {C : ℝ} (hC : 0 ≤ C)
    (hs : S.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪v,S v⟫_ℝ)
    (hb : ∀ v, ⟪v,S v⟫_ℝ ≤ C*‖v‖^2) : ‖S‖ ≤ C := by
  rw [S.norm_eq_iSup_rayleighQuotient hs]
  apply ciSup_le
  intro v
  by_cases hv : v = 0
  · simp [hv,hC]
  · have hn : 0 < ‖v‖^2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    have hp := hpos v
    have hupper := hb v
    change |⟪S v,v⟫_ℝ / ‖v‖^2| ≤ C
    rw [real_inner_comm v (S v),abs_of_nonneg (div_nonneg hp hn.le)]
    exact (div_le_iff₀ hn).2 hupper

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The history-independent Riccati bound is proved for the actual center-regular
PB solution. It is not an assumption on an arbitrary incoming solution. -/
theorem actual_slope_norm_bound {A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p) {MA Mp : ℝ}
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,‖A t‖ ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAs : ∀ t x y,inner ℝ (A t x) y=inner ℝ x (A t y))
    (hAp : ∀ t x,0 ≤ inner ℝ x (A t x))
    {l B : ℝ} (hl : 0 < l) (hAc : ∀ t ≤ 0,∀ x,A t x=(l*(l+B)) • x)
    (hpc : ∀ t ≤ 0,p t=B) {t : ℝ} (ht : 0 ≤ t) :
    ‖slope A p l t‖ ≤ l+MA+Mp+1 := by
  let C := l+MA+Mp+1
  have hC : 0 ≤ C := by dsimp [C] <;> linarith
  have hCbound : MA ≤ C^2-Mp*C := by
    have hc1 : 1 ≤ C-Mp := by dsimp [C] <;> linarith
    have hc2 : MA ≤ C := by dsimp [C] <;> linarith
    have hm := mul_le_mul_of_nonneg_left hc1 hC
    nlinarith
  have hu (s : ℝ) := actual_value_unit_all_time hA hp hMA hMp hAn hpn hAp hl hAc hpc s
  have hsym (s : ℝ) : (slope A p l s).IsSymmetric :=
    slope_symmetric hA hp hMA hMp hAn hpn hAs l s (hu s)
  apply symmetric_norm_bound hC (hsym t)
  · exact slope_nonnegative hA hp hMA hMp hAn hpn hAp hl ht (hu t)
  · apply riccati_quadratic_upper hp hC (show l ≤ C by dsimp [C] <;> linarith)
      hpn hCbound
    · intro s x
      calc
        inner ℝ x (A s x) ≤ ‖x‖*‖A s x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖*(MA*‖x‖) := mul_le_mul_of_nonneg_left
          (((A s).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hAn s) (norm_nonneg x)))
          (norm_nonneg x)
        _ = MA*‖x‖^2 := by ring
    · intro s _;exact hsym s
    · intro s _;exact slope_deriv hA hp hMA hMp hAn hpn l s (hu s)
    · exact slope_initial A p l
    · exact ht

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses
open scoped Topology Matrix.Norms.Frobenius InnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_34
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_34
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_13
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_13_r6c02a9_1 : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
/-- A single late threshold resets EVERY positive symmetric bounded history.
Only the actual preceding round interval is used. -/
theorem uniform_round_reset (basis : OrthonormalBasis ι ℝ E)
    {α p : ℝ → ℝ} (hp : Continuous p) {β p₀ γ θ B l B₀ MA Mp : ℝ}
    (hαlim : Tendsto α atTop (𝓝 β)) (hplim : Tendsto p atTop (𝓝 p₀))
    (hγ : 0 < γ) (hθ : 0 < θ) (hpl : ∀ᶠ t in atTop,γ ≤ p t)
    (hroot : β*B-p₀*θ-θ^2=0) (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hpn : ∀ t,|p t| ≤ Mp) (hl : 0 < l) (hpc : ∀ t ≤ 0,p t=B₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ,∀ j,J ≤ j → ∀ A : ℝ → E →L[ℝ] E,
      Continuous A → (∀ t,‖A t‖ ≤ MA) →
      (∀ t x y,inner ℝ (A t x) y=inner ℝ x (A t y)) →
      (∀ t x,0 ≤ inner ℝ x (A t x)) →
      (∀ t ≤ 0,∀ x,A t x=(l*(l+B₀)) • x) →
      (∀ t ∈ Icc (time j+3*pulse j+dwell j) (time (j+1)),
        A t=α t • (B • (1:E →L[ℝ] E))) →
      ‖orthogonalMatrix basis (slope A p l (time (j+1)))-θ • (1:Matrix ι ι ℝ)‖ ≤ ε := by
  let lam := γ+θ
  have hlam : 0 < lam := by dsimp [lam] <;> linarith
  let C := ‖orthogonalMatrix basis‖*(l+MA+Mp+1)+|θ| * ‖(1:Matrix ι ι ℝ)‖
  let M := ε/2*lam
  have hM : 0 < M := mul_pos (by linarith) hlam
  have hroot' : β*B-(p₀*θ+θ^2)=0 := by linarith
  have hf : Tendsto (fun t : ℝ => ‖(α t*B-(p t*θ+θ^2)) • (1:Matrix ι ι ℝ)‖)
      atTop (𝓝 0) := by
    have hh := (((hαlim.mul_const B).sub ((hplim.mul_const θ).add_const (θ^2))).smul_const
      (1:Matrix ι ι ℝ)).norm
    simpa only [hroot',zero_smul,norm_zero] using hh
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.1 ((hf.eventually (gt_mem_nhds hM)).and hpl)
  have he : Tendsto (fun j => C*Real.exp (-lam*pulse j)) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (pulse_atTop_limit.const_mul_atTop hlam)).const_mul C
    simpa only [Function.comp_apply,neg_mul,mul_zero] using hh
  obtain ⟨J,hJ⟩ := eventually_atTop.1
    ((time_atTop.eventually_ge_atTop a₀).and (he.eventually (gt_mem_nhds (show 0<ε/2 by linarith))))
  refine ⟨J,fun j hj A hA hAn hAs hAp hAc hround => ?_⟩
  let a := time j+3*pulse j+dwell j
  have ha : 0 ≤ a := by dsimp [a] <;> linarith [time_pos j,pulse_pos j,dwell_pos j]
  have hab : a ≤ time (j+1) := by dsimp [a];rw [time_succ];linarith [pulse_pos j]
  have hat (t : ℝ) (ht : t ∈ Icc a (time (j+1))) : a₀ ≤ t := by
    have := (hJ j hj).1
    dsimp [a] at ht
    linarith [ht.1,pulse_pos j,dwell_pos j]
  have hinit : ‖orthogonalMatrix basis (slope A p l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ C := by
    calc
      _ ≤ ‖orthogonalMatrix basis (slope A p l a)‖+‖θ • (1:Matrix ι ι ℝ)‖ := norm_sub_le _ _
      _ ≤ ‖orthogonalMatrix basis‖*(l+MA+Mp+1)+|θ| * ‖(1:Matrix ι ι ℝ)‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add (((orthogonalMatrix basis).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (actual_slope_norm_bound hA hp hMA hMp hAn hpn hAs hAp hl hAc hpc ha)
            (norm_nonneg _))) le_rfl
      _ = C := rfl
  have hforce (t : ℝ) (ht : t ∈ Icc a (time (j+1))) :
      ‖orthogonalMatrix basis (A t)-(p t*θ+θ^2) • (1:Matrix ι ι ℝ)‖ ≤ M := by
    rw [hround t ht,map_smul,map_smul,orthogonalMatrix_one,smul_smul,← sub_smul]
    exact (ha₀ t (hat t ht)).1.le
  have hh := actual_round_reset basis hA hp hMA hMp hAn hpn hAp hl hAc hpc ha
    hlam hM.le (fun t ht => (ha₀ t (hat t ht)).2) hforce hinit
    (time (j+1)) ⟨hab,le_rfl⟩
  have hlen : time (j+1)-a=pulse j := by dsimp [a];rw [time_succ];ring
  rw [hlen] at hh
  have hdiv : M/lam=ε/2 := by dsimp [M];exact mul_div_cancel_right₀ _ (ne_of_gt hlam)
  change _ ≤ C*Real.exp (-lam*pulse j)+M/lam at hh
  rw [hdiv] at hh
  linarith [(hJ j hj).2]

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]

variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n] (slot : Fin n → κ)

variable (s : ℕ → Fin n → ℝ) (j0 : ℕ)
  (hpos : ∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2))

include hpos

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_35
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_35
omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.coefficient_symmetric (b : ξ) (t : ℝ) (x y : E b) :
    inner ℝ (G.coefficient slot s j0 b t x) y=inner ℝ x (G.coefficient slot s j0 b t y) := by
  simp only [HistoryGeometry.coefficient,smul_apply,real_inner_smul_left,inner_smul_right]
  congr 1
  apply angular_symmetric S.r (S.B b) (G.D₀ b) (fun i => S.D b (slot i)) s G.qstar_ge j0 hpos
  intro d x y;cases d with
  | none => exact G.D₀symm b x y
  | some i => exact G.Dsymm b (slot i) x y

omit hpos [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] [NeZero n] in
lemma HistoryGeometry.coefficient_rest (b : ξ) (j : ℕ)
    (t : ℝ) (ht : t ∈ Icc (time j+3*pulse j+dwell j) (time (j+1))) :
    G.coefficient slot s j0 b t=G.α t • (S.B b • (1:E b →L[ℝ] E b)) := by
  rw [HistoryGeometry.coefficient,angular_rest S.r _ _ _ s ht.1 ht.2]

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n] (slot : Fin n → κ)

local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_36_r6c02a9_1 (b : ξ) : NormedAddCommGroup (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_36_r6c02a9_1 (b : ξ) : NormedSpace ℝ (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedSpace
omit [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
/-- Uniform reset for the explicit smooth angular stream, including the first
active period and arbitrary prior admissible control choices. -/
theorem HistoryGeometry.uniform_incoming {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ,∀ j0 j,J ≤ j → ∀ s : ℕ → Fin n → ℝ,
      (∀ k,j0 ≤ k → ∀ t i,packetStretch (s k) (pulse k) t i ∈ Icc (1/2:ℝ) (3/2)) →
      ∀ b,‖orthogonalMatrix (S.basis b) (slope (G.coefficient slot s j0 b) G.drift (G.l b) (time j))-
        S.θ b • (1:Matrix (ι b) (ι b) ℝ)‖ ≤ ε := by
  classical
  have hex (b : ξ) := uniform_round_reset (S.basis b) G.driftContinuous (G.αlimit b) G.driftLimit
    S.hγ (S.hθ b) G.driftLower (S.hroot b) (G.bound_nonneg slot b) G.Mpnonneg
    G.driftBound (G.lpos b) G.driftCenter hε
  choose J hJ using hex
  refine ⟨Finset.univ.sup J+1,fun j0 j hj s hpos b => ?_⟩
  have hji : J b ≤ j-1 := by
    have hsup := Finset.le_sup (s:=Finset.univ) (f:=J) (Finset.mem_univ b)
    omega
  have he : j-1+1=j := by omega
  have hh := hJ b (j-1) hji (G.coefficient slot s j0 b)
    (G.coefficient_smooth slot s j0 hpos b).continuous
    (G.coefficient_bound slot s j0 hpos b)
    (G.coefficient_symmetric slot s j0 hpos b)
    (G.coefficient_nonnegative slot s j0 hpos b)
    (G.coefficient_center slot s j0 b)
    (G.coefficient_rest slot s j0 b (j-1))
  simpa only [he] using hh

omit [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.uniform_radial_tail {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ,∀ j,J ≤ j → ∀ t,time j ≤ t →
      (∀ b,|G.α t-S.β b| ≤ δ) ∧ |G.drift t-S.p₀| ≤ δ ∧ S.γ ≤ G.drift t := by
  have hα : ∀ᶠ t in atTop,∀ b,|G.α t-S.β b| ≤ δ := by
    apply Filter.eventually_all.2
    intro b
    have hh : Tendsto (fun t => |G.α t-S.β b|) atTop (𝓝 0) := by
      simpa only [sub_self,abs_zero] using ((G.αlimit b).sub_const (S.β b)).abs
    exact (hh.eventually (gt_mem_nhds hδ)).mono (fun _ h => h.le)
  have hp : Tendsto (fun t => |G.drift t-S.p₀|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (G.driftLimit.sub_const S.p₀).abs
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hα.and ((hp.eventually (gt_mem_nhds hδ)).and G.driftLower))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (time_atTop.eventually_ge_atTop a)
  exact ⟨J,fun j hj t ht => ⟨(ha t ((hJ j hj).trans ht)).1,
    (ha t ((hJ j hj).trans ht)).2.1.le,(ha t ((hJ j hj).trans ht)).2.2⟩⟩

omit [Nonempty ξ] [Nonempty κ] [∀ b, Nontrivial (ι b)] in
/-- All scalar and incoming thresholds simultaneously, chosen BEFORE the
start index, entire control stream, and current history. -/
theorem HistoryGeometry.eventual_history_conditions (T₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ J : ℕ,∀ j0 j,J ≤ j0 → j0 ≤ j →
      T₀ ≤ pulse j ∧ ρ/4+(pulse j)⁻¹+ρ/4 ≤ ρ ∧
      (∀ t,time j ≤ t → (∀ b,|G.α t-S.β b| ≤ ρ/4) ∧
        |G.drift t-S.p₀| ≤ ρ/4 ∧ S.γ ≤ G.drift t) ∧
      ∀ s : ℕ → Fin n → ℝ,
        (∀ k,j0 ≤ k → ∀ t i,packetStretch (s k) (pulse k) t i ∈ Icc (1/2:ℝ) (3/2)) →
        ∀ b,‖orthogonalMatrix (S.basis b) (slope (G.coefficient slot s j0 b) G.drift (G.l b) (time j))-
          S.θ b • (1:Matrix (ι b) (ι b) ℝ)‖ ≤ ρ/4 := by
  have hquarter : 0 < ρ/4 := by linarith
  obtain ⟨J₁,hJ₁⟩ := G.uniform_incoming slot hquarter
  obtain ⟨J₂,hJ₂⟩ := G.uniform_radial_tail hquarter
  have hi : Tendsto (fun j => (pulse j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp pulse_atTop_limit
  obtain ⟨J₃,hJ₃⟩ := eventually_atTop.1 ((pulse_atTop_limit.eventually_ge_atTop T₀).and
    (hi.eventually (gt_mem_nhds (show 0 < ρ/2 by linarith))))
  refine ⟨max J₁ (max J₂ J₃),fun j0 j hj0 hj => ?_⟩
  have hh := hj0.trans hj
  have h1 : J₁ ≤ j := (le_max_left _ _).trans hh
  have h2 : J₂ ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hh)
  have h3 : J₃ ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  exact ⟨(hJ₃ j h3).1,by linarith [(hJ₃ j h3).2],hJ₂ j h2,hJ₁ j0 j h1⟩

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl HarmonicCounterexample.FiniteControl.SmoothWord
open HarmonicCounterexample.FiniteControl.Frobenius HarmonicCounterexample.Transmission
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_37
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_37
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdEuclideanSpaceFinMatrixProduct
local instance instNormedSpaceRealContinuousLinearMapIdEuclideanSpaceFinMatrixProduct_r6c02a9_1 (d : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] MatrixProduct ι) := ContinuousLinearMap.toNormedSpace
omit [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma PhysicalWord.ideal_factor (S : PulseSystem E ι κ) (w : PhysicalWord κ) :
    (fun x b => orthogonalMatrix (S.basis b) (flow (fun t => ContinuousLinearMap.mul ℝ (E b →L[ℝ] E b)
        (unitPacketCoefficient (fun j => w.amps j x) (fun j => bergerSlowGenerator S.r (S.B b) (S.β b) S.p₀ (S.θ b) 1 (S.D b (w.slot j))) t)) 1 1))=w.ideal S := by
  funext x b
  rw [orthogonalMatrix_packet]
  exact (actual_packet_apply (fun j => w.amps j x) (S.generator ∘ w.slot) b).symm

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma PhysicalWord.value_factor (S : PulseSystem E ι κ) (w : PhysicalWord κ) (H : PulseHistory S) :
    (fun x b => orthogonalMatrix (S.basis b) (Real.exp (-(∫ t in H.a..H.a+H.T,
      scalarBaseline (fun s => H.α (H.a+s)*S.B b) (fun s => H.drift (H.a+s)) (S.θ b) (max 0 (t-H.a)))) •
        (operatorValue (insertWord (H.history b) H.α S.r (S.B b • (1:E b →L[ℝ] E b))
          (fun j => S.D b (w.slot j)) (fun j => w.amps j x) H.a H.T) H.drift (H.l b) (H.a+H.T)*
        Ring.inverse (operatorValue (insertWord (H.history b) H.α S.r (S.B b • (1:E b →L[ℝ] E b))
          (fun j => S.D b (w.slot j)) (fun j => w.amps j x) H.a H.T) H.drift (H.l b) H.a)))) = w.value S H := rfl

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma PhysicalWord.defect_factor (S : PulseSystem E ι κ) (w : PhysicalWord κ) (H : PulseHistory S) :
    (fun x b => orthogonalMatrix (S.basis b) (slope (insertWord (H.history b) H.α S.r
      (S.B b • (1:E b →L[ℝ] E b)) (fun j => S.D b (w.slot j)) (fun j => w.amps j x) H.a H.T)
      H.drift (H.l b) (H.a+H.T))-S.θ b • (1:Matrix (ι b) (ι b) ℝ)) = w.defect S H := rfl

omit [Nonempty κ] [∀ b,Nontrivial (ι b)] in
/-- Packaged uniform estimate with precisely the data that occur in a recursive
center-regular geometric construction. -/
theorem word_physical_C1 (S : PulseSystem E ι κ) (w : PhysicalWord κ) :
    ∃ T₀ ρ C : ℝ,1 ≤ T₀ ∧ 0 < ρ ∧ 1 ≤ C ∧
      ∀ H : PulseHistory S,T₀ ≤ H.T → H.δ+H.T⁻¹+H.ε ≤ ρ →
      ∀ x ∈ w.ball,
        DifferentiableAt ℝ (w.value S H) x ∧ DifferentiableAt ℝ (w.defect S H) x ∧
        max (max ‖w.value S H x-w.ideal S x‖ ‖fderiv ℝ (w.value S H) x-fderiv ℝ (w.ideal S) x‖)
          (max ‖w.defect S H x‖ ‖fderiv ℝ (w.defect S H) x‖) ≤ C*(H.δ+H.T⁻¹+H.ε) := by
  classical
  let : NeZero w.n := ⟨w.n_ne⟩
  obtain ⟨threshold,smallness,constant,hthreshold,hsmallness,hconstant,hestimate⟩ :=
    compact_simultaneous_physical_C1 S.basis
      (EuclideanSpace.basisFun (Fin w.d) ℝ) (isCompact_closedBall _ _) S.r S.p₀ S.γ S.M S.B S.β S.θ
      (fun block index => S.D block (w.slot index))
      (fun block index => S.hD block (w.slot index))
      (fun block index => S.hBD block (w.slot index))
      S.hM S.hB S.hθ S.hγ S.hden S.hroot w.amps
      (fun index => fderiv ℝ (w.amps index))
      (fun point (_ : point ∈ Metric.closedBall (0:w.Parameter) (w.radius+1)) index =>
        ((w.smooth index).differentiable (by simp) point).hasFDerivAt)
      (fun index => (w.smooth index).continuous.continuousOn)
      (fun index => ((w.smooth index).continuous_fderiv (by simp)).continuousOn)
  refine ⟨threshold,smallness,constant,hthreshold,hsmallness,hconstant,?_⟩
  intro H hT hsmall x hx
  have hlocal := hestimate H.T hT H.history H.α H.drift H.MH H.Mb H.l H.B₀ H.a H.δ H.ε
    (Metric.ball (0:w.Parameter) (w.radius+1))
    Metric.isOpen_ball (convex_ball _ _).isPreconnected Metric.ball_subset_closedBall
    H.smooth H.αsmooth H.driftContinuous H.MHnonneg H.Mbnonneg H.αbound H.αnonneg
    H.driftBound H.bound H.nonneg H.round H.lpos H.center H.driftCenter H.apos H.δnonneg H.εnonneg
    H.αclose H.driftClose H.driftLower hsmall H.incoming
  have hball : w.ball ⊆ Metric.ball (0:w.Parameter) (w.radius+1) :=
    Metric.closedBall_subset_ball (by linarith)
  simp only [← w.ideal_factor S,← w.value_factor S H,← w.defect_factor S H]
  exact hlocal x (hball hx)


end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl HarmonicCounterexample.FiniteControl.SmoothWord
open HarmonicCounterexample.FiniteControl.Frobenius HarmonicCounterexample.Transmission
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]

local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_38_r6c02a9_1 (b : ξ) : NormedAddCommGroup (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedAddCommGroupContinuousLinearMapRealIdEuclideanSpaceFinMatrixProduct_1_r6c02a9_1 (d : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin d) →L[ℝ] MatrixProduct ι) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_38_r6c02a9_1 (b : ξ) : NormedSpace ℝ (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedSpace
local instance instNormedSpaceRealContinuousLinearMapIdEuclideanSpaceFinMatrixProduct_1_r6c02a9_1 (d : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] MatrixProduct ι) := ContinuousLinearMap.toNormedSpace
/-- The uniform local producer: the genuine simultaneous Lie packet admits
exact physical whole-period tuning, with all thresholds chosen before histories
and BEFORE the bounded complete diagonal-leg normalizers. -/
theorem local_physical_tuning (S : PulseSystem E ι κ)
    (htrace : ∀ j b,(S.generator j b).trace=0)
    (hfull : ∀ X : MatrixProduct ι,(∀ b,(X b).trace=0) →
      X ∈ LieSubalgebra.lieSpan ℝ _ (Set.range S.generator))
    (target : ∀ b,Matrix.SpecialLinearGroup (ι b) ℝ)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ (w : PhysicalWord κ) (T₀ ρ : ℝ),1 ≤ T₀ ∧ 0 < ρ ∧
      ∀ H : PulseHistory S,T₀ ≤ H.T → H.δ+H.T⁻¹+H.ε ≤ ρ →
      ∀ K : MatrixProduct ι,‖K‖ ≤ K₀ →
      ∃ x ∈ w.ball,∀ b,∃ c : ℝ,c ∈ Ioo (1/2:ℝ) (3/2) ∧
        wholePeriod K (w.defect S H x) (w.value S H x) b=
          c • ((slProductToUnits target:MatrixProduct ι) b) := by
  classical
  obtain ⟨d,n,hn,slot,amps,A,ha,hΦs,hΦ₀,hΦjet⟩ :=
    smooth_SL_packet_submersion S.generator htrace hfull target
  let Φ := fun x => flow (fun t => ContinuousLinearMap.mul ℝ (MatrixProduct ι)
    (unitPacketCoefficient (fun j => amps j x) (S.generator ∘ slot) t)) 1 1
  have hΦs' : ContDiff ℝ ∞ Φ := hΦs
  obtain ⟨R,σ,hR,hσ,hatt⟩ := Frobenius.whole_period_uniform_attainment (slProductToUnits target) Φ
    (fderiv ℝ Φ) A hΦs'.continuous (hΦs'.continuous_fderiv (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hΦ₀ (by convert! hΦjet using 1) hK₀
  let w : PhysicalWord κ := ⟨d,n,hn.out,slot,amps,ha,R,hR⟩
  obtain ⟨T₀,ρ,C,hT₀,hρ,hC,hworks⟩ := word_physical_C1 S w
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨w,T₀,min ρ (σ/C),hT₀,lt_min hρ (div_pos hσ hCpos),?_⟩
  intro H hT hsmall K hK
  have heσ : C*(H.δ+H.T⁻¹+H.ε) ≤ σ := by
    have he := (le_div_iff₀ hCpos).1 (hsmall.trans (min_le_right ρ (σ/C)))
    simpa only [mul_comm] using he
  have hlocal := hworks H hT (hsmall.trans (min_le_left ρ (σ/C)))
  apply hatt K (w.defect S H) (w.value S H) (fderiv ℝ (w.defect S H)) (fderiv ℝ (w.value S H)) hK
  · intro x hx;exact (hlocal x hx).2.1.hasFDerivAt
  · intro x hx;exact (hlocal x hx).1.hasFDerivAt
  · intro x hx;exact ((le_max_left _ _).trans ((le_max_right _ _).trans (hlocal x hx).2.2)).trans heσ
  · intro x hx;exact ((le_max_left _ _).trans ((le_max_left _ _).trans (hlocal x hx).2.2)).trans heσ
  · intro x hx;exact ((le_max_right _ _).trans ((le_max_right _ _).trans (hlocal x hx).2.2)).trans heσ
  · intro x hx;exact ((le_max_right _ _).trans ((le_max_left _ _).trans (hlocal x hx).2.2)).trans heσ

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses FiniteControl.SmoothWord
open scoped Topology ContDiff BigOperators
variable {κ : Type*} (w : PhysicalWord κ)

lemma PhysicalWord.zero_admissible : (0:Fin w.n → ℝ) ∈ w.admissible := Or.inl rfl

lemma PhysicalWord.amplitudes_admissible {x : w.Parameter} (hx : x ∈ w.ball) :
    (fun i => w.amps i x) ∈ w.admissible := Or.inr ⟨x,hx,rfl⟩

/-- The same compact parameter ball works in every later pulse, with a
threshold independent of histories or later parameter choices. -/
theorem PhysicalWord.admissible_stretch_threshold : ∃ J : ℕ,∀ j,J ≤ j →
    ∀ a ∈ w.admissible,∀ t i,packetStretch a (pulse j) t i ∈ Icc (1/2:ℝ) (3/2) := by
  obtain ⟨U,hU,hbound⟩ := w.admissible_uniform_bound
  obtain ⟨C,hC,hpos⟩ := packetStretch_uniform_positive w.n
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (pulse_atTop_limit.eventually_ge_atTop (2*C*U))
  exact ⟨J,fun j hj a ha => hpos a U (pulse j) hU (hbound a ha) (pulse_pos j) (hJ j hj)⟩

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl HarmonicCounterexample.FiniteControl.Frobenius
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n] (slot : Fin n → κ)

local instance instNormedAddCommGroupContinuousLinearMapRealId_solutions_39_r6c02a9_1 (b : ξ) : NormedAddCommGroup (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapId_solutions_39_r6c02a9_1 (b : ξ) : NormedSpace ℝ (E b →L[ℝ] E b) := ContinuousLinearMap.toNormedSpace
omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] [NeZero n] in
lemma HistoryGeometry.coefficient_causal {s u : ℕ → Fin n → ℝ} {j0 j : ℕ}
    (he : ∀ i < j,s i=u i) {t : ℝ} (ht : t ≤ time j) (b : ξ) :
    G.coefficient slot s j0 b t=G.coefficient slot u j0 b t := by
  dsimp [HistoryGeometry.coefficient]
  rw [angular_causal S.r _ _ _ G.qstar j0 he ht]

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] [NeZero n] in
lemma HistoryGeometry.packet_causal {s u : ℕ → Fin n → ℝ} {j0 j : ℕ}
    (he : ∀ i < j+1,s i=u i) :
    G.packet slot s j0 j=G.packet slot u j0 j ∧ G.defect slot s j0 j=G.defect slot u j0 j := by
  have ht1 : time j ∈ Icc 0 (time (j+1)) :=
    ⟨(time_pos j).le,time_strictMono.monotone (by omega)⟩
  have ht2 : time j+pulse j ∈ Icc 0 (time (j+1)) := by
    constructor
    · linarith [time_pos j,pulse_pos j]
    · rw [time_succ];linarith [dwell_pos j,pulse_pos j]
  have hcoeff (b : ξ) : EqOn (G.coefficient slot s j0 b) (G.coefficient slot u j0 b)
      (Icc 0 (time (j+1))) := fun t ht => G.coefficient_causal slot he ht.2 b
  constructor
  · funext b
    simp only [HistoryGeometry.packet,(operator_history_eq (hcoeff b) G.drift (G.l b) ht1).1,
      (operator_history_eq (hcoeff b) G.drift (G.l b) ht2).1]
  · funext b
    simp only [HistoryGeometry.defect,slope_history_eq (hcoeff b) G.drift (G.l b) ht2]

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_41
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_41
/-- One smooth infinite stream simultaneously tunes every whole-period packet.
All thresholds precede EVERY history. The bounded normalizers may be any
predetermined actual complete diagonal legs; they do not supply transmissions. -/
theorem global_physical_tuning (S : PulseSystem E ι κ) (G : HistoryGeometry S)
    (htrace : ∀ j b,(S.generator j b).trace=0)
    (hfull : ∀ X : MatrixProduct ι,(∀ b,(X b).trace=0) →
      X ∈ LieSubalgebra.lieSpan ℝ _ (Set.range S.generator))
    (target : ∀ b,Matrix.SpecialLinearGroup (ι b) ℝ)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ w : PhysicalWord κ,∃ J : ℕ,∀ j0,J ≤ j0 →
      ∀ K : ℕ → MatrixProduct ι,(∀ j,j0 ≤ j → ‖K j‖ ≤ K₀) →
      ∃ s : ℕ → Fin w.n → ℝ,
        (∀ j,s j ∈ w.admissible) ∧ (∀ j,j<j0 → s j=0) ∧
        (∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2)) ∧
        ∀ j,j0 ≤ j → ∀ b,∃ c : ℝ,c ∈ Ioo (1/2:ℝ) (3/2) ∧
          wholePeriod (K j) (G.defect w.slot s j0 j) (G.packet w.slot s j0 j) b=
            c • ((slProductToUnits target:MatrixProduct ι) b) := by
  classical
  obtain ⟨w,T₀,ρ,hT₀,hρ,htune⟩ := local_physical_tuning S htrace hfull target hK₀
  let : NeZero w.n := ⟨w.n_ne⟩
  obtain ⟨J₁,hJ₁⟩ := G.eventual_history_conditions w.slot T₀ hρ
  obtain ⟨J₂,hJ₂⟩ := w.admissible_stretch_threshold
  refine ⟨w,max J₁ J₂,fun j0 hj0 K hK => ?_⟩
  have hj1 : J₁ ≤ j0 := (le_max_left _ _).trans hj0
  have hj2 : J₂ ≤ j0 := (le_max_right _ _).trans hj0
  let good (j : ℕ) (s : ℕ → Fin w.n → ℝ) (a : Fin w.n → ℝ) : Prop :=
    (j<j0 → a=0) ∧ (j0 ≤ j → ∀ b,∃ c : ℝ,c ∈ Ioo (1/2:ℝ) (3/2) ∧
      wholePeriod (K j) (G.defect w.slot (Function.update s j a) j0 j)
        (G.packet w.slot (Function.update s j a) j0 j) b=
          c • ((slProductToUnits target:MatrixProduct ι) b))
  have produce : ∀ j s,(∀ i < j,s i ∈ w.admissible) → (∀ i,j ≤ i → s i=0) →
      ∃ a ∈ w.admissible,good j s a := by
    intro j s hs hz
    by_cases hj : j0 ≤ j
    · have hsall (i : ℕ) : s i ∈ w.admissible := by
        by_cases hi : i<j
        · exact hs i hi
        · rw [hz i (by omega)];exact w.zero_admissible
      have hpos : ∀ k,j0 ≤ k → ∀ t i,packetStretch (s k) (pulse k) t i ∈ Icc (1/2:ℝ) (3/2) :=
        fun k hk => hJ₂ k (hj2.trans hk) (s k) (hsall k)
      obtain ⟨hT,hsmall,hr,hin⟩ := hJ₁ j0 j hj1 hj
      have hquarter : 0 ≤ ρ/4 := by linarith
      let H := G.pulseHistory w.slot s j0 j (ρ/4) (ρ/4) hpos hj (hz j le_rfl)
        hquarter hquarter hr (hin s hpos)
      obtain ⟨x,hx,hxTune⟩ := htune H hT hsmall (K j) (hK j hj)
      let a : Fin w.n → ℝ := fun i => w.amps i x
      have hc (b : ξ) : w.coefficient S H b x=G.coefficient w.slot (Function.update s j a) j0 b := by
        change insertWord (G.coefficient w.slot s j0 b) G.α S.r (S.B b • (1:E b →L[ℝ] E b))
          (fun i => S.D b (w.slot i)) a (time j) (pulse j)=_
        exact (coefficient_update S.r _ (G.D₀ b) _ s a G.qstar G.α hj (hz j le_rfl)).symm
      have hv : w.value S H x=G.packet w.slot (Function.update s j a) j0 j := by
        funext b
        unfold PhysicalWord.value HistoryGeometry.packet
        rw [hc b]
        rfl
      have hd : w.defect S H x=G.defect w.slot (Function.update s j a) j0 j := by
        funext b
        unfold PhysicalWord.defect HistoryGeometry.defect
        rw [hc b]
        rfl
      refine ⟨a,w.amplitudes_admissible hx,?_,?_⟩
      · intro h;omega
      · intro _
        rw [←hv,←hd]
        exact hxTune
    · refine ⟨0,w.zero_admissible,fun _ => rfl,?_⟩
      intro h;exact (hj h).elim
  obtain ⟨s,hs,hgood⟩ := CausalConstruction.causal_choice 0 w.admissible good produce
  refine ⟨s,hs,fun j hj => (hgood j).1 hj,?_,?_⟩
  · intro j hj
    exact hJ₂ j (hj2.trans hj) (s j) (hs j)
  · intro j hj
    have ht := (hgood j).2 hj
    have he : ∀ i < j+1,s i=Function.update (fun k => if k<j then s k else 0) j (s j) i := by
      intro i hi
      by_cases hij : i=j
      · subst i;simp
      · rw [Function.update_of_ne hij,ite_eq_left (by omega)]
    obtain ⟨hv,hd⟩ := G.packet_causal w.slot (j0:=j0) he
    rw [←hv,←hd] at ht
    exact ht

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.Transmission
open Set
open scoped Matrix.Norms.Frobenius
variable {β : Type*} [Fintype β] {ι : β → Type*}
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)]

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Undo ONLY the harmless scalar pulse normalization. The scalar logarithmic
cost is separated from the genuine diagonal factor of the entire leg. -/
lemma unnormalize_whole_leg {Fa Fc Fd U V P D M : R} {I c : ℝ}
    (hvalue : Fd=(U+V*P)*Fc)
    (htune : (U+V*P)*(Real.exp (-I) • (Fc*Fa))=c • (D*M)) :
    Fd*Fa=(Real.exp I*c) • (D*M) := by
  have he := congrArg (fun X : R => Real.exp I • X) htune
  rw [mul_smul_comm,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul] at he
  rw [hvalue,mul_assoc]
  simpa only [smul_smul] using he

end HarmonicCounterexample.Transmission

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]

variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma zero_stretch (j : ℕ) (t : ℝ) (i : Fin n) :
    packetStretch (0:Fin n → ℝ) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2) := by
  norm_num [packetStretch]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_42
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_42
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_14
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_14_r6c02a9_1 (b : ξ) : NormedSpace ℝ ((E b →L[ℝ] E b) →L[ℝ] Matrix (ι b) (ι b) ℝ) := ContinuousLinearMap.toNormedSpace
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_15
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_15_r6c02a9_1 (b : ξ) : NormedSpace ℝ (Matrix (ι b) (ι b) ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdForallMatrix_solutions_1
local instance instNormedSpaceRealContinuousLinearMapIdForallMatrix_solutions_1_r6c02a9_1 (b : ξ) : NormedSpace ℝ ((ι b → ℝ) →L[ℝ] Matrix (ι b) (ι b) ℝ) := ContinuousLinearMap.toNormedSpace
omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] [NeZero n] in
lemma HistoryGeometry.baseCoefficient_eq (slot : Fin n → κ) (j0 : ℕ) (b : ξ) :
    G.baseCoefficient j0 b=G.coefficient slot 0 j0 b := by
  funext t
  unfold HistoryGeometry.baseCoefficient HistoryGeometry.coefficient angular
  have he : (fun j => activeIncrement S.r (S.B b • (1:E b →L[ℝ] E b))
      (fun i => S.D b (slot i)) 0 j0 j t)=fun _ => (0:E b →L[ℝ] E b) := by
    funext j
    dsimp [activeIncrement]
    split_ifs
    · exact increment_zero S.r _ _ rfl t
    · rfl
  rw [he,tsum_zero,add_zero]

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.baseCoefficient_diagonal (d₀ : ∀ b,ι b → ℝ)
    (hd₀ : ∀ b,orthogonalMatrix (S.basis b) (G.D₀ b)=Matrix.diagonal (d₀ b))
    (j0 : ℕ) (b : ξ) (t : ℝ) :
    orthogonalMatrix (S.basis b) (G.baseCoefficient j0 b t)=Matrix.diagonal (fun i =>
      G.α t*((base G.qstar j0 t)^S.r*S.B b+
        ((base G.qstar j0 t)^S.r-(base G.qstar j0 t)^(S.r-1))*d₀ b i)) := by
  simp only [HistoryGeometry.baseCoefficient,PulseTaylor.angular,map_smul,map_add,
    orthogonalMatrix_one,hd₀]
  ext i j
  by_cases h : i=j
  · subst j;simp [Matrix.diagonal_apply_eq,smul_eq_mul]
  · simp [h,smul_eq_mul]

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b,Nontrivial (ι b)] in
lemma HistoryGeometry.legLambda_properties (slot : Fin n → κ) (d₀ : ∀ b,ι b → ℝ)
    (hd₀ : ∀ b,orthogonalMatrix (S.basis b) (G.D₀ b)=Matrix.diagonal (d₀ b)) (j0 : ℕ) (b : ξ) :
    ∃ N : ι b → ℝ,(∀ i,0 ≤ N i) ∧
      (∀ i,Continuous (G.legLambda d₀ j0 b i)) ∧
      (∀ i t,|G.legLambda d₀ j0 b i t| ≤ N i) ∧
      (∀ i t,0 ≤ G.legLambda d₀ j0 b i t) := by
  have hp : ∀ j,j0 ≤ j → ∀ t i,packetStretch ((0:ℕ → Fin n → ℝ) j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2) :=
    fun j _ t i => zero_stretch j t i
  have hbc := G.baseCoefficient_eq slot j0 b
  have hc : Continuous (G.baseCoefficient j0 b) := by
    rw [hbc];exact (G.coefficient_smooth slot 0 j0 hp b).continuous
  have he (i : ι b) (t : ℝ) : G.legLambda d₀ j0 b i t=
      matrixEntry i i (orthogonalMatrix (S.basis b) (G.baseCoefficient j0 b t)) := by
    rw [matrixEntry_apply,G.baseCoefficient_diagonal d₀ hd₀,Matrix.diagonal_apply_eq]
    rfl
  let N : ι b → ℝ := fun i => ‖matrixEntry i i‖*‖orthogonalMatrix (S.basis b)‖*G.bound slot b
  refine ⟨N,fun i => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (G.bound_nonneg slot b),?_,?_,?_⟩
  · intro i
    have hf : G.legLambda d₀ j0 b i=fun t => matrixEntry i i (orthogonalMatrix (S.basis b) (G.baseCoefficient j0 b t)) := funext (he i)
    rw [hf];exact (matrixEntry i i).continuous.comp ((orthogonalMatrix (S.basis b)).continuous.comp hc)
  · intro i t
    rw [he i t,← Real.norm_eq_abs]
    calc
      _ ≤ ‖matrixEntry i i‖*‖orthogonalMatrix (S.basis b) (G.baseCoefficient j0 b t)‖ := (matrixEntry i i).le_opNorm _
      _ ≤ ‖matrixEntry i i‖*(‖orthogonalMatrix (S.basis b)‖*‖G.baseCoefficient j0 b t‖) :=
        mul_le_mul_of_nonneg_left ((orthogonalMatrix (S.basis b)).le_opNorm _) (norm_nonneg _)
      _ ≤ N i := by
        dsimp [N];rw [mul_assoc,hbc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (G.coefficient_bound slot 0 j0 hp b t) (norm_nonneg _)) (norm_nonneg _)
  · intro i t
    rw [he i t,matrixEntry_apply,orthogonalMatrix_apply,OrthonormalBasis.repr_apply_apply,hbc]
    exact G.coefficient_nonnegative slot 0 j0 hp b t (S.basis b i)

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b, Nontrivial (ι b)] in
lemma HistoryGeometry.leg_normalizer (slot : Fin n → κ) (d₀ : ∀ b,ι b → ℝ)
    (hd₀ : ∀ b,orthogonalMatrix (S.basis b) (G.D₀ b)=Matrix.diagonal (d₀ b)) (j0 j : ℕ) (b : ξ) :
    ∃ D : (Matrix (ι b) (ι b) ℝ)ˣ,
      (D:Matrix (ι b) (ι b) ℝ)=G.legU d₀ j0 j b+S.θ b • G.legV d₀ j0 j b ∧
      (∀ i,0 < (D:Matrix (ι b) (ι b) ℝ) i i) ∧
      ‖(↑D⁻¹:Matrix (ι b) (ι b) ℝ)*G.legV d₀ j0 j b‖ ≤
        ‖diagonalL (ι:=ι b)‖*(S.θ b)⁻¹ := by
  obtain ⟨N,hN,hc,hb,hp⟩ := G.legLambda_properties slot d₀ hd₀ j0 b
  apply actual_diagonal_normalizer (fun i => (hc i).comp (continuous_const.add continuous_id))
    (G.driftContinuous.comp (continuous_const.add continuous_id)) N hN G.Mpnonneg
    (fun i t => hb i _) (fun t => G.driftBound _) (fun i t _ => hp i _) ?_ (S.hθ b)
  rw [time_succ];linarith [pulse_pos j,dwell_pos j]

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]
variable {S : PulseSystem E ι κ} (G : HistoryGeometry S) {n : ℕ} [NeZero n] (slot : Fin n → κ)

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_43
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_43
omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b, Nontrivial (ι b)] in
lemma HistoryGeometry.actual_leg_restart (d₀ : ∀ b,ι b → ℝ)
    (hd₀ : ∀ b,orthogonalMatrix (S.basis b) (G.D₀ b)=Matrix.diagonal (d₀ b))
    (s : ℕ → Fin n → ℝ) (j0 j : ℕ)
    (hpos : ∀ k,j0 ≤ k → ∀ t i,packetStretch (s k) (pulse k) t i ∈ Icc (1/2:ℝ) (3/2))
    (hj : j0 ≤ j) (b : ξ) :
    orthogonalMatrix (S.basis b) (operatorValue (G.coefficient slot s j0 b) G.drift (G.l b) (time (j+1)))=
      (G.legU d₀ j0 j b+G.legV d₀ j0 j b*
        orthogonalMatrix (S.basis b) (slope (G.coefficient slot s j0 b) G.drift (G.l b) (time j+pulse j)))*
      orthogonalMatrix (S.basis b) (operatorValue (G.coefficient slot s j0 b) G.drift (G.l b) (time j+pulse j)) := by
  obtain ⟨N,hN,hc,hb,hp⟩ := G.legLambda_properties slot d₀ hd₀ j0 b
  have hA := (G.coefficient_smooth slot s j0 hpos b).continuous
  have hbound := G.coefficient_bound slot s j0 hpos b
  have hnonneg := G.coefficient_nonnegative slot s j0 hpos b
  have hdiag (t : ℝ) (ht : t ∈ Ico (time j+pulse j) (time (j+1))) :
      orthogonalMatrix (S.basis b) (G.coefficient slot s j0 b t)=
        Matrix.diagonal (fun i => G.legLambda d₀ j0 b i t) := by
    change orthogonalMatrix (S.basis b) (G.α t • angular _ _ _ _ _ _ _ _)=_
    rw [angular_leg _ _ _ _ _ hj ht.1 ht.2.le]
    exact G.baseCoefficient_diagonal d₀ hd₀ j0 b t
  have he := actual_diagonal_restart (S.basis b) N (G.l b) hA G.driftContinuous hc
    (G.bound_nonneg slot b) G.Mpnonneg hN hbound G.driftBound hb hdiag
    (time (j+1)) ⟨by rw [time_succ];linarith [pulse_pos j,dwell_pos j],le_rfl⟩
  change _=G.legU d₀ j0 j b*_
    +G.legV d₀ j0 j b*orthogonalMatrix (S.basis b)
      (operatorVelocity (G.coefficient slot s j0 b) G.drift (G.l b) (time j+pulse j)) at he
  have hu := operatorValue_isUnit hA G.driftContinuous (G.bound_nonneg slot b) G.Mpnonneg
    hbound G.driftBound hnonneg (G.lpos b) (t:=time j+pulse j) (by linarith [time_pos j,pulse_pos j])
  have hs : operatorVelocity (G.coefficient slot s j0 b) G.drift (G.l b) (time j+pulse j)=
      slope (G.coefficient slot s j0 b) G.drift (G.l b) (time j+pulse j)*
        operatorValue (G.coefficient slot s j0 b) G.drift (G.l b) (time j+pulse j) := by
    ext x;exact (slope_value hu x).symm
  rw [hs,orthogonalMatrix_mul,← mul_assoc,← add_mul] at he
  exact he

omit [Fintype ξ] [Nonempty ξ] [Nonempty κ] [∀ b, Nontrivial (ι b)] in
/-- Attainment in normalized pulse coordinates gives the actual WHOLE period,
with its scalar exactly separated. -/
theorem HistoryGeometry.exact_period (d₀ : ∀ b,ι b → ℝ)
    (hd₀ : ∀ b,orthogonalMatrix (S.basis b) (G.D₀ b)=Matrix.diagonal (d₀ b))
    (s : ℕ → Fin n → ℝ) (j0 j : ℕ)
    (hpos : ∀ k,j0 ≤ k → ∀ t i,packetStretch (s k) (pulse k) t i ∈ Icc (1/2:ℝ) (3/2))
    (hj : j0 ≤ j) (b : ξ) (D : (Matrix (ι b) (ι b) ℝ)ˣ)
    (hD : (D:Matrix (ι b) (ι b) ℝ)=G.legU d₀ j0 j b+S.θ b • G.legV d₀ j0 j b)
    (M : Matrix (ι b) (ι b) ℝ) {c : ℝ}
    (htune : wholePeriod ((↑D⁻¹:Matrix (ι b) (ι b) ℝ)*G.legV d₀ j0 j b)
      (G.defect slot s j0 j b) (G.packet slot s j0 j b)=c • M) :
    G.transmission slot s j0 j b=
      (Real.exp (∫ t in time j..time j+pulse j,G.baseline j b t)*c) • ((D:Matrix (ι b) (ι b) ℝ)*M) := by
  let P := orthogonalMatrix (S.basis b) (slope (G.coefficient slot s j0 b) G.drift (G.l b) (time j+pulse j))
  have hf := full_leg_factor (G.legU d₀ j0 j b) (G.legV d₀ j0 j b) P
    (G.packet slot s j0 j b) (S.θ b) D hD
  have he := congrArg (fun X => (D:Matrix (ι b) (ι b) ℝ)*X) hf
  rw [←mul_assoc,Units.mul_inv,one_mul] at he
  change (G.legU d₀ j0 j b+G.legV d₀ j0 j b*P)*G.packet slot s j0 j b=
    (D:Matrix (ι b) (ι b) ℝ)*wholePeriod _ (G.defect slot s j0 j b) (G.packet slot s j0 j b) at he
  rw [htune,Matrix.mul_smul] at he
  have hv := G.actual_leg_restart slot d₀ hd₀ s j0 j hpos hj b
  have hp : G.packet slot s j0 j b=
      Real.exp (-(∫ t in time j..time j+pulse j,G.baseline j b t)) •
        (orthogonalMatrix (S.basis b) (operatorValue (G.coefficient slot s j0 b) G.drift (G.l b) (time j+pulse j))*
        orthogonalMatrix (S.basis b) (Ring.inverse (operatorValue (G.coefficient slot s j0 b) G.drift (G.l b) (time j)))) := by
    simp only [HistoryGeometry.packet,map_smul,orthogonalMatrix_mul]
  rw [hp] at he
  have hu := unnormalize_whole_leg hv he
  simpa only [HistoryGeometry.transmission,orthogonalMatrix_mul] using hu

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set Filter Schedule Pulses AngularStream FiniteControl.SmoothWord
open HarmonicCounterexample.Transmission HarmonicCounterexample.FiniteControl
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ξ κ : Type*} [Fintype ξ] [Nonempty ξ] [Nonempty κ]
  {E : ξ → Type*} {ι : ξ → Type*}
  [∀ b,NormedAddCommGroup (E b)] [∀ b,InnerProductSpace ℝ (E b)] [∀ b,FiniteDimensional ℝ (E b)]
  [∀ b,Fintype (ι b)] [∀ b,DecidableEq (ι b)] [∀ b,Nontrivial (ι b)]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdForallMatrix_solutions_2
local instance instNormedSpaceRealContinuousLinearMapIdForallMatrix_solutions_2_r6c02a9_1 (b : ξ) : NormedSpace ℝ ((ι b → ℝ) →L[ℝ] Matrix (ι b) (ι b) ℝ) := ContinuousLinearMap.toNormedSpace
/-- One actual infinite center-regular equation realizes ALL the requested
complete-period transmissions. Its normalizers are the true second-order
post-pulse columns U,V, not supplied targets or asymptotic substitutes. -/
theorem global_actual_transmission_oai (S : PulseSystem E ι κ) (G : HistoryGeometry S)
    (d₀ : ∀ b,ι b → ℝ)
    (hd₀ : ∀ b,orthogonalMatrix (S.basis b) (G.D₀ b)=Matrix.diagonal (d₀ b))
    (htrace : ∀ j b,(S.generator j b).trace=0)
    (hfull : ∀ X : MatrixProduct ι,(∀ b,(X b).trace=0) →
      X ∈ LieSubalgebra.lieSpan ℝ _ (Set.range S.generator))
    (target : ∀ b,Matrix.SpecialLinearGroup (ι b) ℝ) :
    ∃ w : PhysicalWord κ,∃ J : ℕ,∀ j0,J ≤ j0 →
      ∃ s : ℕ → Fin w.n → ℝ,
        (∀ j,s j ∈ w.admissible) ∧ (∀ j,j<j0 → s j=0) ∧
        (∀ j,j0 ≤ j → ∀ t i,packetStretch (s j) (pulse j) t i ∈ Icc (1/2:ℝ) (3/2)) ∧
        ∀ j,j0 ≤ j → ∀ b,∃ D : (Matrix (ι b) (ι b) ℝ)ˣ,
          (D:Matrix (ι b) (ι b) ℝ)=G.legU d₀ j0 j b+S.θ b • G.legV d₀ j0 j b ∧
          (∀ i,0 < (D:Matrix (ι b) (ι b) ℝ) i i) ∧
          ∃ c : ℝ,c ∈ Ioo (1/2:ℝ) (3/2) ∧
            G.transmission w.slot s j0 j b=
              (Real.exp (∫ t in time j..time j+pulse j,G.baseline j b t)*c) •
                ((D:Matrix (ι b) (ι b) ℝ)*((target b):Matrix (ι b) (ι b) ℝ)) := by
  classical
  let K₀ : ℝ := ∑ b : ξ,‖diagonalL (ι:=ι b)‖*(S.θ b)⁻¹
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg (fun b _ => mul_nonneg (norm_nonneg _) (inv_nonneg.2 (S.hθ b).le))
  obtain ⟨w,J,htune⟩ := global_physical_tuning S G htrace hfull target hK₀
  let : NeZero w.n := ⟨w.n_ne⟩
  refine ⟨w,J,fun j0 hj0 => ?_⟩
  let D (j : ℕ) (b : ξ) := (G.leg_normalizer w.slot d₀ hd₀ j0 j b).choose
  have hD (j : ℕ) (b : ξ) := (G.leg_normalizer w.slot d₀ hd₀ j0 j b).choose_spec
  let K (j : ℕ) : MatrixProduct ι := fun b => (↑(D j b)⁻¹:Matrix (ι b) (ι b) ℝ)*G.legV d₀ j0 j b
  have hK (j : ℕ) (_ : j0 ≤ j) : ‖K j‖ ≤ K₀ := by
    apply (pi_norm_le_iff_of_nonneg hK₀).2
    intro b
    exact (hD j b).2.2.trans (Finset.single_le_sum
      (fun c _ => mul_nonneg (norm_nonneg (diagonalL (ι:=ι c))) (inv_nonneg.2 (S.hθ c).le)) (Finset.mem_univ b))
  obtain ⟨s,hs,hzero,hpos,he⟩ := htune j0 hj0 K hK
  refine ⟨s,hs,hzero,hpos,fun j hj b => ?_⟩
  obtain ⟨c,hc,ht⟩ := he j hj b
  refine ⟨D j b,(hD j b).1,(hD j b).2.1,c,hc,?_⟩
  apply G.exact_period w.slot d₀ hd₀ s j0 j hpos hj b (D j b) (hD j b).1 _ ht

end HarmonicCounterexample.LinearODE

end

end OAI
end

theorem solution.{u_1, u_2, u_3, u_4} : type_of% @OAI.HarmonicCounterexample.LinearODE.global_actual_transmission_oai.{u_1, u_2, u_3, u_4} := @OAI.HarmonicCounterexample.LinearODE.global_actual_transmission_oai.{u_1, u_2, u_3, u_4}
