-- Prove2me | solution 1 for OAI.FourierLLogL.paperMain
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T00:23:27.68859+00:00
-- url     : https://prove2.me/submissions/5b937d0b-5067-4564-8af2-0a7666d30759

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.Star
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Interval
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
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_2a.hex_8d.Def_FourierLLogL
import Definitions.hex_16.hex_00.Def_OAIQ535FL000
import Theorems.hex_82.hex_02.Thm_OAI_FourierLLogL_Dyadic_gridProof

section
-- module Solutions.OAIQ535FL.Compat
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ535FL.Fourier_HeightLayers
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

 

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace FourierLLogL


theorem fourier_of_real (k : ℤ) (x : ℝ) :
    fourier k (x : Torus) = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

 
theorem fourierCoeff_eq_integral (f : Torus → ℂ) (k : ℤ) :
    fourierCoeff f k = ∫ x, f x * fourier (-k) x ∂circleMeasure := by
  simp only [fourierCoeff, circleMeasure, smul_eq_mul, mul_comm]



theorem MemLLogL.integrable {f : Torus → ℂ} (hf : MemLLogL f) :
    Integrable f circleMeasure := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (hf.2.div_const (Real.log 2)).mono' hf.1
  refine Filter.Eventually.of_forall fun x ↦ ?_
  apply (le_div_iff₀ hlog).2
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num) (le_add_of_nonneg_right (norm_nonneg _)))
    (norm_nonneg _)



theorem continuous_symmetricPartialSum (f : Torus → ℂ) (N : ℕ) :
    Continuous (symmetricPartialSum f N) := by
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul (fourier k).continuous

theorem measurable_symmetricPartialSum (f : Torus → ℂ) (N : ℕ) :
    Measurable (symmetricPartialSum f N) :=
  (continuous_symmetricPartialSum f N).measurable

 
theorem symmetricPartialSum_congr_ae {f g : Torus → ℂ}
    (hfg : f =ᵐ[circleMeasure] g) (N : ℕ) (x : Torus) :
    symmetricPartialSum f N x = symmetricPartialSum g N x := by
  have hcoeff : fourierCoeff f = fourierCoeff g := fourierCoeff_congr_ae hfg
  simp only [symmetricPartialSum, hcoeff]

theorem symmetricPartialSum_add {f g : Torus → ℂ}
    (hf : Integrable f circleMeasure) (hg : Integrable g circleMeasure)
    (N : ℕ) (x : Torus) :
    symmetricPartialSum (f + g) N x =
      symmetricPartialSum f N x + symmetricPartialSum g N x := by
  simp only [symmetricPartialSum, fourierCoeff.add hf hg, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]

theorem symmetricPartialSum_const_mul (f : Torus → ℂ) (c : ℂ)
    (N : ℕ) (x : Torus) :
    symmetricPartialSum (fun y ↦ c * f y) N x = c * symmetricPartialSum f N x := by
  simp only [symmetricPartialSum, fourierCoeff.const_mul, Finset.mul_sum, mul_assoc]

 
theorem norm_fourierCoeff_le (f : Torus → ℂ) (k : ℤ) :
    ‖fourierCoeff f k‖ ≤ ∫ x, ‖f x‖ ∂circleMeasure := by
  calc
    ‖fourierCoeff f k‖ ≤ ∫ x, ‖fourier (-k) x * f x‖ ∂circleMeasure :=
      norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ ∂circleMeasure := by
      congr 1
      funext x
      simp [fourier_apply, Circle.norm_coe]





theorem exists_measurable_null_of_ae {p : Torus → Prop}
    (hp : ∀ᵐ x ∂circleMeasure, p x) :
    ∃ E : Set Torus, MeasurableSet E ∧ circleMeasure E = 0 ∧ ∀ x ∉ E, p x := by
  obtain ⟨E, hsub, hE, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  refine ⟨E, hE, hzero, ?_⟩
  intro x hx
  by_contra h
  exact hx (hsub h)




theorem fourierCoeff_tsum {F : ℕ → Torus → ℂ}
    (hF : ∀ j, Integrable (F j) circleMeasure)
    (hsum : Summable (fun j ↦ ∫ x, ‖F j x‖ ∂circleMeasure)) (k : ℤ) :
    fourierCoeff (fun x ↦ ∑' j, F j x) k = ∑' j, fourierCoeff (F j) k := by
  have hint : ∀ j, Integrable (fun x ↦ fourier (-k) x * F j x) circleMeasure :=
    fun j ↦ (hF j).fourier_smul (-k)
  have hs : Summable (fun j ↦ ∫ x, ‖fourier (-k) x * F j x‖ ∂circleMeasure) := by
    simpa only [norm_mul, fourier_apply, Circle.norm_coe, one_mul] using hsum
  simpa only [fourierCoeff, circleMeasure, smul_eq_mul, tsum_mul_left] using
    (integral_tsum_of_summable_integral_norm hint hs).symm

 

theorem symmetricPartialSum_tsum {F : ℕ → Torus → ℂ}
    (hF : ∀ j, Integrable (F j) circleMeasure)
    (hsum : Summable (fun j ↦ ∫ x, ‖F j x‖ ∂circleMeasure)) (N : ℕ) (x : Torus) :
    symmetricPartialSum (fun y ↦ ∑' j, F j y) N x =
      ∑' j, symmetricPartialSum (F j) N x := by
  simp only [symmetricPartialSum, fourierCoeff_tsum hF hsum, ← tsum_mul_right]
  symm
  apply Summable.tsum_finsetSum
  intro k _
  exact (hsum.of_norm_bounded (fun j ↦ norm_fourierCoeff_le (F j) k)).mul_right _



theorem heightLayerSet_nullMeasurable {f : Torus → ℂ} (hf : MemLLogL f) (j : ℕ) :
    NullMeasurableSet (heightLayerSet f j) circleMeasure := by
  exact (nullMeasurableSet_le aemeasurable_const hf.1.norm.aemeasurable).inter
    (nullMeasurableSet_lt hf.1.norm.aemeasurable aemeasurable_const)

theorem heightLayerSet_pairwise_disjoint (f : Torus → ℂ) :
    Pairwise (fun i j ↦ Disjoint (heightLayerSet f i) (heightLayerSet f j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hmono : Monotone (fun n : ℕ ↦ Real.exp ((2 : ℝ) ^ n)) :=
    Real.exp_monotone.comp (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge ((hmono (by omega : i + 2 ≤ j + 1)).trans hxj.1)) hxi.2
  · exact (not_lt_of_ge ((hmono (by omega : j + 2 ≤ i + 1)).trans hxi.1)) hxj.2

theorem MemLLogL.heightLayer_integrable {f : Torus → ℂ} (hf : MemLLogL f) (j : ℕ) :
    Integrable (heightLayer f j) circleMeasure :=
  hf.integrable.indicator₀ (heightLayerSet_nullMeasurable hf j)

theorem heightLayerMass_nonneg (f : Torus → ℂ) (j : ℕ) :
    0 ≤ heightLayerMass f j :=
  integral_nonneg (fun x ↦ norm_nonneg (f x))

theorem heightLayerMass_eq_integral_norm {f : Torus → ℂ} (hf : MemLLogL f) (j : ℕ) :
    heightLayerMass f j = ∫ x, ‖heightLayer f j x‖ ∂circleMeasure := by
  rw [heightLayerMass, ← integral_indicator₀ (heightLayerSet_nullMeasurable hf j)]
  simp only [heightLayer, norm_indicator_eq_indicator_norm]

 

theorem MemLLogL.summable_weighted_heightLayerMass {f : Torus → ℂ} (hf : MemLLogL f) :
    Summable (fun j ↦ (2 : ℝ) ^ (j + 1) * heightLayerMass f j) := by
  have hD : Summable (fun j ↦ ∫ x in heightLayerSet f j,
      ‖f x‖ * Real.log (2 + ‖f x‖) ∂circleMeasure) :=
    (hasSum_integral_iUnion_ae (heightLayerSet_nullMeasurable hf)
      ((heightLayerSet_pairwise_disjoint f).mono (fun _ _ h ↦ h.aedisjoint))
      hf.2.integrableOn).summable
  refine hD.of_nonneg_of_le
    (fun j ↦ mul_nonneg (by positivity) (heightLayerMass_nonneg f j)) ?_
  intro j
  rw [heightLayerMass, ← integral_const_mul]
  apply integral_mono_ae (hf.integrable.norm.integrableOn.const_mul _) hf.2.integrableOn
  filter_upwards [ae_restrict_mem₀ (heightLayerSet_nullMeasurable hf j)] with x hx
  have hlog : (2 : ℝ) ^ (j + 1) ≤ Real.log (2 + ‖f x‖) := by
    calc
      (2 : ℝ) ^ (j + 1) = Real.log (Real.exp ((2 : ℝ) ^ (j + 1))) := (Real.log_exp _).symm
      _ ≤ Real.log (2 + ‖f x‖) :=
        Real.log_le_log (Real.exp_pos _) (hx.1.trans (by linarith))
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hlog (norm_nonneg (f x))

 
theorem MemLLogL.summable_heightLayer_norm {f : Torus → ℂ} (hf : MemLLogL f) :
    Summable (fun j ↦ ∫ x, ‖heightLayer f j x‖ ∂circleMeasure) := by
  simp_rw [← heightLayerMass_eq_integral_norm hf]
  apply hf.summable_weighted_heightLayerMass.of_nonneg_of_le
    (heightLayerMass_nonneg f)
  intro j
  exact le_mul_of_one_le_left (heightLayerMass_nonneg f j)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))



theorem MemLLogL.boundedPart_integrable {f : Torus → ℂ} (hf : MemLLogL f) :
    Integrable (boundedPart f) circleMeasure :=
  hf.integrable.indicator₀ (nullMeasurableSet_lt hf.1.norm.aemeasurable aemeasurable_const)

theorem norm_boundedPart_le (f : Torus → ℂ) (x : Torus) :
    ‖boundedPart f x‖ ≤ Real.exp 2 := by
  by_cases hx : ‖f x‖ < Real.exp 2
  · simpa [boundedPart, hx] using hx.le
  · simp [boundedPart, hx, Real.exp_nonneg]

theorem norm_heightLayer_le (f : Torus → ℂ) (j : ℕ) (x : Torus) :
    ‖heightLayer f j x‖ ≤ Real.exp ((2 : ℝ) ^ (j + 2)) := by
  by_cases hx : x ∈ heightLayerSet f j
  · simpa only [heightLayer, Set.indicator_of_mem hx] using hx.2.le
  · simp only [heightLayer, Set.indicator_of_notMem hx, norm_zero]
    exact Real.exp_nonneg _

 
theorem mem_boundedPart_or_heightLayerSet (f : Torus → ℂ) (x : Torus) :
    ‖f x‖ < Real.exp 2 ∨ ∃ j : ℕ, x ∈ heightLayerSet f j := by
  classical
  by_cases hlo : ‖f x‖ < Real.exp 2
  · exact Or.inl hlo
  right
  have hex : ∃ n : ℕ, ‖f x‖ < Real.exp ((2 : ℝ) ^ (n + 1)) := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖f x‖
    refine ⟨n, ?_⟩
    have hp : (n + 1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n + 1))
    have he := Real.add_one_le_exp ((2 : ℝ) ^ (n + 1))
    linarith
  have hn : 0 < Nat.find hex := by
    by_contra hn
    have hn0 : Nat.find hex = 0 := by omega
    exact hlo (by simpa only [hn0, zero_add, pow_one] using Nat.find_spec hex)
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex))
  · have hidx : Nat.find hex - 1 + 2 = Nat.find hex + 1 := by omega
    simpa only [hidx] using Nat.find_spec hex

 

theorem boundedPart_add_tsum_heightLayer (f : Torus → ℂ) (x : Torus) :
    boundedPart f x + ∑' j, heightLayer f j x = f x := by
  classical
  by_cases hlo : ‖f x‖ < Real.exp 2
  · have hz : ∀ j, heightLayer f j x = 0 := by
      intro j
      have hnot : x ∉ heightLayerSet f j := by
        intro hx
        have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
          simpa only [pow_one] using
            (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone
              (by omega : 1 ≤ j + 1)
        exact (not_le_of_gt hlo) ((Real.exp_le_exp.mpr hp).trans hx.1)
      exact Set.indicator_of_notMem hnot f
    simp [boundedPart, hlo, hz]
  · obtain ⟨j, hj⟩ := (mem_boundedPart_or_heightLayerSet f x).resolve_left hlo
    have hs : (∑' k, heightLayer f k x) = heightLayer f j x := by
      apply tsum_eq_single j
      intro k hkj
      have hk : x ∉ heightLayerSet f k := by
        intro hk
        exact Set.disjoint_left.mp (heightLayerSet_pairwise_disjoint f hkj) hk hj
      exact Set.indicator_of_notMem hk f
    rw [hs]
    simp [boundedPart, hlo, heightLayer, hj]

 

theorem MemLLogL.symmetricPartialSum_heightDecomposition {f : Torus → ℂ}
    (hf : MemLLogL f) (N : ℕ) (x : Torus) :
    symmetricPartialSum f N x = symmetricPartialSum (boundedPart f) N x +
      ∑' j, symmetricPartialSum (heightLayer f j) N x := by
  have htail : (fun y ↦ ∑' j, heightLayer f j y) = f - boundedPart f := by
    funext y
    have h := boundedPart_add_tsum_heightLayer f y
    change (∑' j, heightLayer f j y) = f y - boundedPart f y
    exact eq_sub_of_add_eq' h
  have hint : Integrable (fun y ↦ ∑' j, heightLayer f j y) circleMeasure := by
    rw [htail]
    exact hf.integrable.sub hf.boundedPart_integrable
  have hdecomp : f = boundedPart f + (fun y ↦ ∑' j, heightLayer f j y) := by
    funext y
    exact (boundedPart_add_tsum_heightLayer f y).symm
  calc
    symmetricPartialSum f N x =
        symmetricPartialSum (boundedPart f + (fun y ↦ ∑' j, heightLayer f j y)) N x :=
      congrArg (fun g ↦ symmetricPartialSum g N x) hdecomp
    _ = symmetricPartialSum (boundedPart f) N x +
        symmetricPartialSum (fun y ↦ ∑' j, heightLayer f j y) N x :=
      symmetricPartialSum_add hf.boundedPart_integrable hint N x
    _ = symmetricPartialSum (boundedPart f) N x +
        ∑' j, symmetricPartialSum (heightLayer f j) N x := by
      rw [symmetricPartialSum_tsum hf.heightLayer_integrable hf.summable_heightLayer_norm]

end FourierLLogL

end

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Endpoint
attribute [-instance] _root_.OAI.FourierLLogL.instCompactSpaceLaw _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deduction of the L log L theorem from a good set estimate -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace OAI

namespace FourierLLogL

theorem measurable_symmetricMaximal (f : Torus → ℂ) : Measurable (symmetricMaximal f) :=
  Measurable.iSup (fun N => (measurable_symmetricPartialSum f N).norm.ennreal_ofReal)

theorem symmetricMaximal_mul (f : Torus → ℂ) (c : ℂ) (x : Torus) :
    symmetricMaximal (fun y => c * f y) x = ENNReal.ofReal ‖c‖ * symmetricMaximal f x := by
  simp only [symmetricMaximal, symmetricPartialSum_const_mul, norm_mul,
    ENNReal.ofReal_mul (norm_nonneg c), ENNReal.mul_iSup]

/-- Transfer the good-set estimates to summable pointwise majorants for a sequence.
Finitely many terms per point may not have been bounded. We include the untransformed term
for use with approximations. -/
theorem GoodBound.ae_tail_majorant
    (hgb : GoodBound) (F : ℕ → Torus → ℂ) (w : ℕ → ℝ) (L : ℕ)
    (hF : ∀ j, Integrable (F j) circleMeasure)
    (hw : ∀ j, 0 < w j)
    (hsum : Summable (fun j => (2:ℝ)^j * w j))
    (hm : ∀ j, (∫ x, ‖F j x‖ ∂circleMeasure) ≤ w j)
    (hh : ∀ j, ∀ᵐ x ∂circleMeasure, ‖F j x‖ ≤ w j * Real.exp ((2:ℝ)^(j+L))) :
    ∀ᵐ x ∂circleMeasure, ∃ b : ℕ → ℝ, Summable b ∧ ∀ᶠ j : ℕ in atTop,
      ∀ N, ‖symmetricPartialSum (F j) N x‖ + ‖F j x‖ ≤ b j := by
  classical
  obtain ⟨C, hC, hG⟩ := hgb
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hG
  let D := L + j₀
  have hg (j : ℕ) : ∃ G : Set Torus, MeasurableSet G ∧
      circleMeasure Gᶜ ≤ ENNReal.ofReal (C / ((j:ℝ) + 1)^2) ∧
      (∫⁻ x in G, symmetricMaximal (F j) x ∂circleMeasure)
        ≤ ENNReal.ofReal (w j * (C * (2:ℝ)^(j+D))) := by
    let f (x : Torus) : ℂ := (((w j)⁻¹ : ℝ) : ℂ) * F j x
    have winv : 0 < (w j)⁻¹ := inv_pos.mpr (hw j)
    have hf (x : Torus) : ‖f x‖ = (w j)⁻¹ * ‖F j x‖ := by
      simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos winv]
    have hnorm : (∫ x, ‖f x‖ ∂circleMeasure) ≤ 1 := by
      simp_rw [hf]
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hm j) winv.le).trans (le_of_eq (inv_mul_cancel₀ (hw j).ne'))
    have hheight : ∀ᵐ x ∂circleMeasure, ‖f x‖ ≤ Real.exp ((2:ℝ)^(j+D)) := by
      filter_upwards [hh j] with x hx
      calc
        ‖f x‖ = (w j)⁻¹ * ‖F j x‖ := hf x
        _ ≤ (w j)⁻¹ * (w j * Real.exp ((2:ℝ)^(j+L))) :=
          mul_le_mul_of_nonneg_left hx winv.le
        _ = Real.exp ((2:ℝ)^(j+L)) := by field_simp [(hw j).ne']
        _ ≤ Real.exp ((2:ℝ)^(j+D)) := Real.exp_monotone
          (pow_le_pow_right₀ (by norm_num) (by dsimp [D]; omega))
    obtain ⟨G, hs, hsize, hi⟩ := hj₀ (j+D) (by dsimp [D]; omega) f ((hF j).const_mul _) hnorm
      hheight
    refine ⟨G, hs, hsize.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · apply div_le_div_of_nonneg_left hC (by positivity)
      gcongr
      simp
    have heq : F j = (fun x => ((w j : ℝ) : ℂ) * f x) := by
      ext1 x
      dsimp [f]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hw j).ne',
        Complex.ofReal_one, one_mul]
    rw [heq]
    simp_rw [symmetricMaximal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw j)]
    rw [lintegral_const_mul _ (measurable_symmetricMaximal f), ENNReal.ofReal_mul (hw j).le]
    exact mul_le_mul_right hi _
  choose G hGm hGsize hGi using hg
  have hCs : Summable (fun j : ℕ => C / ((j:ℝ)+1)^2) := by
    have hh : Summable (fun n : ℕ => 1 / ((n+1:ℕ):ℝ)^2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
    simpa [div_eq_mul_inv] using hh.mul_left C
  have hcompl : (∑' j, circleMeasure (G j)ᶜ) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hGsize).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg _ hCs]
    · exact ENNReal.ofReal_lt_top
    · intro n; positivity
  let M (j : ℕ) (x : Torus) :=
    (G j).indicator (symmetricMaximal (F j)) x + ENNReal.ofReal ‖F j x‖
  have hM (j : ℕ) : AEMeasurable (M j) circleMeasure :=
    (((measurable_symmetricMaximal _).indicator (hGm _)).aemeasurable).add
      ((hF j).norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have ht : ∫⁻ x, (∑' j, M j x) ∂circleMeasure ≠ ∞ := by
    have hhM (j : ℕ) : (∫⁻ x, M j x ∂circleMeasure)
          ≤ ENNReal.ofReal (w j * (C * (2:ℝ)^(j+D)) + w j) := by
      dsimp only [M]
      rw [lintegral_add_left ((measurable_symmetricMaximal _).indicator (hGm _)),
        lintegral_indicator (hGm j),
        ← ofReal_integral_eq_lintegral_ofReal (hF j).norm
          (ae_of_all _ fun x => norm_nonneg _),
        ENNReal.ofReal_add (by have := hw j; positivity) (hw j).le]
      exact add_le_add (hGi j) (ENNReal.ofReal_le_ofReal (hm j))
    rw [lintegral_tsum hM]
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hhM).trans_lt ?_
    have hwS : Summable w := hsum.of_nonneg_of_le (fun n => (hw n).le) (fun n =>
      le_mul_of_one_le_left (hw n).le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
    have hfull : Summable (fun j => w j * (C * (2:ℝ)^(j+D)) + w j) :=
      ((hsum.mul_left (C*(2:ℝ)^D)).add hwS).congr fun n => by
        simp only [pow_add]
        ring
    rw [← ENNReal.ofReal_tsum_of_nonneg _ hfull]
    · exact ENNReal.ofReal_lt_top
    · intro n; have := hw n; positivity
  filter_upwards [ae_eventually_notMem hcompl, ae_lt_top' (AEMeasurable.tsum hM) ht] with x hx hx'
  refine ⟨fun n => (M n x).toReal, ENNReal.summable_toReal hx'.ne, ?_⟩
  filter_upwards [hx] with j hj
  intro N
  have hmn := ENNReal.ne_top_of_tsum_ne_top hx'.ne j
  rw [← ENNReal.toReal_ofReal
    (add_nonneg (norm_nonneg (symmetricPartialSum _ _ _)) (norm_nonneg _))]
  apply ENNReal.toReal_mono hmn
  simp only [M, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  have : x ∈ G j := by simpa using hj
  rw [Set.indicator_of_mem this]
  exact add_le_add_left (le_iSup (fun N => ENNReal.ofReal ‖symmetricPartialSum (F j) N x‖) N) _

lemma integrable_continuous {f : Torus → ℂ} (hf : Continuous f) :
    Integrable f circleMeasure := by
  apply hf.integrable_of_hasCompactSupport
  exact IsClosed.isCompact (isClosed_tsupport f)

theorem eventually_partialSum_trigPoly {p : C(Torus, ℂ)} (h : p ∈ trigPolys) :
    ∀ᶠ N : ℕ in atTop, ∀ x, symmetricPartialSum p N x = p x := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k, rfl⟩ := hp
    filter_upwards [eventually_ge_atTop k.natAbs] with N hN
    intro x
    simp only [symmetricPartialSum, fourierCoeff_fourier]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hk
      exfalso
      apply hk
      simp only [Finset.mem_Icc]
      omega
  | zero => filter_upwards with N x using symmetricPartialSum_zero N x
  | add p q _ _ hp hq =>
    filter_upwards [hp, hq] with N hpN hqN
    intro x
    change symmetricPartialSum ((p : Torus → ℂ) + (q : Torus → ℂ)) N x = p x + q x
    rw [symmetricPartialSum_add (integrable_continuous p.continuous)
      (integrable_continuous q.continuous), hpN x, hqN x]
  | smul c p _ hp =>
    filter_upwards [hp] with N hpN
    intro x
    change symmetricPartialSum (fun y => c * p y) N x = c * p x
    rw [symmetricPartialSum_const_mul, hpN x]

lemma exists_bounded_trigPoly_approx (f : Torus → ℂ)
    (hf : Integrable f circleMeasure)
    (B : ℝ) (hB : 0 < B) (hb : ∀ᵐ x ∂circleMeasure, ‖f x‖ ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : C(Torus, ℂ), p ∈ trigPolys ∧
      (∫ x, ‖f x - p x‖ ∂circleMeasure) ≤ ε ∧ ∀ x, ‖p x‖ ≤ B + 1 := by
  obtain ⟨g, hg, hgi⟩ :=
    hf.exists_boundedContinuous_integral_sub_le (show 0 < ε/4 by linarith)
  let k (x : Torus) : ℂ := (B / max B ‖g x‖) • g x
  have hk : Continuous k := by
    have h1 : Continuous fun x => max B ‖g x‖ := continuous_const.max g.continuous.norm
    exact (continuous_const.div h1 (fun x => ne_of_gt (lt_max_of_lt_left hB))).smul g.continuous
  let k' : C(Torus, ℂ) := ⟨k, hk⟩
  have hkB (x : Torus) : ‖k x‖ ≤ B := by
    have hm : 0 < max B ‖g x‖ := lt_max_of_lt_left hB
    simp only [k, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hB hm)]
    exact (mul_le_mul_of_nonneg_left (le_max_right B ‖g x‖) (div_pos hB hm).le).trans
      (div_mul_cancel₀ B hm.ne').le
  have hdk (x : Torus) (hx : ‖f x‖ ≤ B) : ‖f x - k x‖ ≤ 2 * ‖f x - g x‖ := by
    suffices H : ‖g x - k x‖ ≤ ‖f x - g x‖ by
      have hi := dist_triangle (f x) (g x) (k x)
      simp only [dist_eq_norm] at hi
      linarith
    rcases le_total ‖g x‖ B with hxg | hxg
    · simp [k, max_eq_left hxg, hB.ne']
    have hp : 0 < ‖g x‖ := hB.trans_le hxg
    have hxone : (0:ℝ) ≤ 1 - B/‖g x‖ := sub_nonneg.mpr ((div_le_one hp).mpr hxg)
    calc
      ‖g x - k x‖ = ‖((1:ℝ)-B/‖g x‖) • g x‖ := by
        rw [sub_smul, one_smul]; simp only [k, max_eq_right hxg]
      _ = ‖g x‖ - B := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hxone, sub_mul, one_mul,
          div_mul_cancel₀ B hp.ne']
      _ ≤ ‖g x‖ - ‖f x‖ := sub_le_sub_left hx _
      _ ≤ ‖f x - g x‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have hkc : k' ∈ closure (trigPolys : Set _) := by
    change k' ∈ trigPolys.topologicalClosure
    rw [trigPolys, span_fourier_closure_eq_top]; trivial
  obtain ⟨p, hps, hp⟩ := Metric.mem_closure_iff.mp hkc (min 1 (ε / 2)) (by positivity)
  have hp' (x : Torus) : ‖k x - p x‖ < min 1 (ε / 2) := by
    change ‖k' x - p x‖ < _
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hp
  refine ⟨p, hps, ?_, fun x => ?_⟩
  · calc
      _ ≤ ∫ x, (2 * ‖f x - g x‖ + (ε / 2)) ∂circleMeasure := by
        apply integral_mono_ae (hf.sub (integrable_continuous p.continuous)).norm
          (((hf.sub hgi).norm.const_mul _).add (integrable_const _))
        filter_upwards [hb] with x hx
        have h1 := dist_triangle (f x) (k x) (p x)
        simp only [dist_eq_norm] at h1
        exact h1.trans (add_le_add (hdk x hx)
          ((hp' x).le.trans (min_le_right _ _)))
      _ = 2 * (∫ x, ‖f x - g x‖ ∂circleMeasure) + (ε/2) := by
        rw [integral_add (show Integrable (fun x => 2 * ‖f x - g x‖) _ from ((hf.sub hgi).norm.const_mul _)) (integrable_const _),
          integral_const_mul]; simp
      _ ≤ ε := by linarith
  · have h1 := norm_sub_norm_le (p x) (k x)
    rw [norm_sub_rev] at h1
    have h2 := ((hp' x).le.trans (min_le_left _ _))
    linarith [hkB x]


private lemma pad_pos (j) : 0 < pad j := by unfold pad; positivity

private lemma summable_pad : Summable (fun j => (2:ℝ)^j * pad j) := by
  simp only [pad, ← mul_pow]
  exact summable_geometric_of_norm_lt_one (by norm_num)


private lemma pad_height (j : ℕ) :
    Real.exp ((2:ℝ)^(j+2)) ≤ pad j * Real.exp ((2:ℝ)^(j+4)) := by
  have hj : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
  have hex : (4:ℝ)^j ≤ Real.exp ((3:ℝ) * j) := by
    have h3 := Real.add_one_le_exp 3
    rw [mul_comm 3, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num at h3 <;> linarith) _
  have Hmul : (4:ℝ)^j * Real.exp ((2:ℝ)^(j+2)) ≤ Real.exp ((2:ℝ)^(j+4)) := by
    refine (mul_le_mul_of_nonneg_right hex (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_monotone
    simp only [pow_add]
    linarith
  simp only [pad, one_div, inv_pow, ← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<4^j)).mpr
  rw [mul_comm]
  exact Hmul

theorem GoodBound.ae_convergence_bounded (hgb : GoodBound) (f : Torus → ℂ)
    (hf : Integrable f circleMeasure) (B : ℝ) (hB : 0 < B)
    (hb : ∀ᵐ x ∂circleMeasure, ‖f x‖ ≤ B) :
    ∀ᵐ x ∂circleMeasure, Tendsto (fun N : ℕ ↦ symmetricPartialSum f N x) atTop (𝓝 (f x)) := by
  choose p hp hm hpB using
    (fun j => exists_bounded_trigPoly_approx f hf B hB hb (pad j) (pad_pos j))
  let F (j : ℕ) (x : Torus) : ℂ := f x - p j x
  have hFi (j) : Integrable (F j) circleMeasure :=
    hf.sub (integrable_continuous (p j).continuous)
  let w (j : ℕ) : ℝ := (2*B+1) * pad j
  have hw (j) : 0 < w j := mul_pos (by linarith) (pad_pos _)
  have hs : Summable fun j => (2:ℝ)^j * w j :=
    (summable_pad.mul_left (2*B+1)).congr fun j => by dsimp only [w] <;> ring
  have hmw (j) : (∫ x, ‖F j x‖ ∂circleMeasure) ≤ w j :=
    (hm j).trans (le_mul_of_one_le_left (pad_pos j).le (by linarith))
  have hheight (j) : ∀ᵐ x ∂circleMeasure, ‖F j x‖ ≤ w j * Real.exp ((2:ℝ)^(j+4)) := by
    filter_upwards [hb] with x hx
    calc
      ‖F j x‖ ≤ ‖f x‖ + ‖p j x‖ := norm_sub_le _ _
      _ ≤ (2*B+1)*Real.exp ((2:ℝ)^(j+2)) := by
        have := hpB j x
        have : 1 ≤ Real.exp ((2:ℝ)^(j+2)) := Real.one_le_exp (by positivity)
        nlinarith
      _ ≤ w j * Real.exp ((2:ℝ)^(j+4)) := by
        dsimp only [w]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (pad_height j) (by linarith)
  filter_upwards [hgb.ae_tail_majorant F w 4 hFi hw hs hmw hheight] with x hx
  obtain ⟨b, hsum, hmaj⟩ := hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj, hj'⟩ :=
    (hmaj.and (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventually_partialSum_trigPoly (hp j)] with N hN
  have hfdecomp : f = F j + (p j : Torus → ℂ) := by ext; simp [F]
  calc
    dist (symmetricPartialSum f N x) (f x)
        = ‖symmetricPartialSum (F j) N x - F j x‖ := by
          nth_rw 1 2 [hfdecomp]
          rw [symmetricPartialSum_add (hFi j) (integrable_continuous (p j).continuous),
            hN x, dist_eq_norm]
          simp only [Pi.add_apply, add_sub_add_right_eq_sub]
    _ ≤ ‖symmetricPartialSum (F j) N x‖ + ‖F j x‖ := norm_sub_le _ _
    _ ≤ b j := hj N
    _ < ε := hj'

theorem GoodBound.main_bound_consequence (hgb : GoodBound)
    {f : Torus → ℂ} (hf : MemLLogL f) :
    ∃ E : Set Torus, MeasurableSet E ∧ circleMeasure E = 0 ∧ ∀ x ∉ E,
      Tendsto (fun N : ℕ ↦ symmetricPartialSum f N x) atTop (𝓝 (f x)) := by
  classical
  let w (j : ℕ) := heightLayerMass f j + pad j
  have hw (j : ℕ) : 0 < w j :=
    add_pos_of_nonneg_of_pos (heightLayerMass_nonneg f _) (pad_pos _)
  have hs : Summable (fun j => (2:ℝ)^j * w j) := by
    have hs' := hf.summable_weighted_heightLayerMass.mul_left ((1:ℝ)/2)
    refine (hs'.add summable_pad).congr ?_
    intro j
    dsimp only [w]
    rw [pow_succ]; ring
  have hm (j) : (∫ x, ‖heightLayer f j x‖ ∂circleMeasure) ≤ w j := by
    rw [← heightLayerMass_eq_integral_norm hf]
    apply le_add_of_nonneg_right
    exact (pad_pos j).le
  have hh (j) : ∀ᵐ x ∂circleMeasure,
      ‖heightLayer f j x‖ ≤ w j * Real.exp ((2:ℝ)^(j+4)) := by
    refine ae_of_all _ fun x => ((norm_heightLayer_le f j x).trans (pad_height j)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (heightLayerMass_nonneg _ _)) (Real.exp_nonneg _)
  have hbConv := hgb.ae_convergence_bounded _ hf.boundedPart_integrable _
    (Real.exp_pos _) (ae_of_all _ (norm_boundedPart_le f))
  have hConv (j) := hgb.ae_convergence_bounded _ (hf.heightLayer_integrable j) _
    (Real.exp_pos _) (ae_of_all _ (norm_heightLayer_le f j))
  apply exists_measurable_null_of_ae
  filter_upwards [hbConv, ae_all_iff.mpr hConv,
    hgb.ae_tail_majorant _ w 4 hf.heightLayer_integrable hw hs hm hh] with x hb hc hx
  obtain ⟨b, hsum, hmaj⟩ := hx
  obtain ⟨k, hk⟩ := eventually_atTop.1 hmaj
  have hbd (j : ℕ) : BddAbove (Set.range
      (fun N : ℕ => ‖symmetricPartialSum (heightLayer f j) N x‖)) :=
    ((hc j).norm).bddAbove_range
  choose r hr using hbd
  let b' (j : ℕ) := if j < k then r j else b j
  have hs' : Summable b' := by
    apply (summable_nat_add_iff k).mp
    have hh := (summable_nat_add_iff k).mpr hsum
    simpa [b'] using hh
  have hmaj' (j N) : ‖symmetricPartialSum (heightLayer f j) N x‖ ≤ b' j := by
    dsimp [b']
    split_ifs with H
    · exact hr j (Set.mem_range_self N)
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hk j (by omega) N)
  have ht := tendsto_tsum_of_dominated_convergence hs' hc
    (Eventually.of_forall fun N j => hmaj' j N)
  have h := hb.add ht

  simpa only [hf.symmetricPartialSum_heightDecomposition, boundedPart_add_tsum_heightLayer] using h

end FourierLLogL

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Coordinates
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Using period one in real coordinates -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL

namespace Period

lemma measurable_unitInt : MeasurableSet unitInt := measurableSet_Ico

theorem measurable_circle : Measurable circle :=
  AddCircle.measurable_mk'.comp (measurable_const.mul measurable_id)

lemma map_circle_volume : Measure.map circle μ₁ = circleMeasure := by
  let t : ℝ := 2*π
  have ht : 0 < t := Real.two_pi_pos
  let φ (x : ℝ) := t*x
  have h : Measurable φ := measurable_const.mul measurable_id
  change Measure.map (((↑) : ℝ → AddCircle t) ∘ φ) μ₁ = _
  rw [← Measure.map_map AddCircle.measurable_mk' h]
  have hf : φ ⁻¹' Ico 0 (0+t) = unitInt := by
    ext x
    simp only [unitInt, mem_Ico, mem_preimage, zero_add, φ]
    constructor
    · intro ⟨hx, hy⟩; constructor <;> nlinarith
    · intro ⟨hx, hy⟩; constructor <;> nlinarith
  rw [μ₁, ← hf, ← Measure.restrict_map h measurableSet_Ico,
    Real.map_volume_mul_left ht.ne', Measure.restrict_smul,
    Measure.restrict_congr_set Ico_ae_eq_Ioc, Measure.map_smul,
    (AddCircle.measurePreserving_mk t 0).map_eq, AddCircle.volume_eq_smul_haarAddCircle,
    smul_smul, abs_of_pos (inv_pos.mpr ht), ← ENNReal.ofReal_mul (inv_pos.mpr ht).le,
    inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one, one_smul]
  all_goals first
    | rfl
    | exact AddCircle.measurable_mk'.aemeasurable

lemma periodic_circle : Function.Periodic circle 1 := by
  intro x
  simp only [circle, mul_add, mul_one, AddCircle.coe_add_period]

theorem measurable_coord : Measurable coord :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2*π) 0).measurable).div_const _

lemma coord_circle_eq {x : ℝ} (hx : x ∈ unitInt) : coord (circle x) = x := by
  let t := (2 * π)
  have ht : (0:ℝ) < t := Real.two_pi_pos
  change (((AddCircle.equivIco t 0 ((t*x:ℝ):AddCircle t)).val) / t) = x
  have h : t * x ∈ Ico 0 (0+t) := by
    rcases hx with ⟨h1,h2⟩
    simp only [mem_Ico]
    constructor <;> nlinarith
  rw [AddCircle.equivIco_coe_eq h]
  exact mul_div_cancel_left₀ _ ht.ne'

lemma phase_cont (u) : Continuous (phase u) := by unfold phase; fun_prop
lemma phase_unimod (u x) : ‖phase u x‖ = 1 := by
  simp [phase, Complex.norm_exp]

lemma fourier_circle (n : ℤ) (x : ℝ) : fourier n (circle x) = phase n x := by
  simp only [circle, fourier_of_real, phase, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_assoc]

lemma phase_periodic (n : ℤ) : Function.Periodic (phase n) 1 :=
  fun x => by rw [← fourier_circle, ← fourier_circle, periodic_circle x]

lemma sum_eq (f : Torus → ℂ) (hf : Measurable f) (N x) :
    symmetricPartialSum f N (circle x) = sumReal (f ∘ circle) N x := by
  simp only [symmetricPartialSum, sumReal, fourierCoeff_eq_integral, ← map_circle_volume]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [integral_map (f:=fun x => f x * fourier (-n) x) measurable_circle.aemeasurable
    ((hf.mul (fourier _).continuous.measurable).aestronglyMeasurable)]
  simp only [fourier_circle, Function.comp_def]

end Period

namespace Period

lemma cost_transfer (f : Torus → ℂ) (hf : Measurable f)
    (j : ℕ) (C : ℝ) (G : Set ℝ) (hG : MeasurableSet G)
    (hsize : μ₁ Gᶜ ≤ ENNReal.ofReal (C / ((j:ℝ) + 1)^2))
    (hint : (∫⁻ x in G, maxReal (f ∘ circle) x ∂μ₁) ≤ ENNReal.ofReal (C * (2:ℝ)^j)) :
    HasMaxCost f j C := by
  let S := coord ⁻¹' G
  have hS : MeasurableSet S := measurable_coord hG
  refine ⟨S, hS, ?_, ?_⟩
  · rw [← map_circle_volume, Measure.map_apply measurable_circle hS.compl]
    have heq : circle ⁻¹' Sᶜ =ᵐ[μ₁] Gᶜ := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurable_unitInt] with x hx
      change (coord (circle x) ∉ G) = (x ∉ G)
      rw [coord_circle_eq hx]
    rwa [measure_congr heq]
  · rw [← lintegral_indicator hS, ← map_circle_volume,
      lintegral_map ((measurable_symmetricMaximal _).indicator hS) measurable_circle]
    rw [← lintegral_indicator hG] at hint
    convert hint using 1
    all_goals try with_reducible_and_instances rfl
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurable_unitInt] with x hx
    have heq : symmetricMaximal f (circle x) = maxReal (f ∘ circle) x := by
      simp only [symmetricMaximal, maxReal, sum_eq f hf]
    by_cases h : x ∈ G <;> simp [S, coord_circle_eq hx, heq, h]

end Period

lemma HasMaxCost.add {f g : Torus → ℂ} {C D : ℝ} {j : ℕ}
    (hF : HasMaxCost f j C) (hG : HasMaxCost g j D)
    (hf : Integrable f circleMeasure) (hg : Integrable g circleMeasure)
    (hC : 0 ≤ C) (hD : 0 ≤ D) : HasMaxCost (f+g) j (C+D) := by
  obtain ⟨F, hFm, hFs, hFi⟩ := hF
  obtain ⟨G, hGm, hGs, hGi⟩ := hG
  refine ⟨F ∩ G, hFm.inter hGm, ?_, ?_⟩
  · rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity), Set.compl_inter]
    exact (measure_union_le _ _).trans (add_le_add hFs hGs)
  · have h (x : Torus) :
        symmetricMaximal (f + g) x ≤ symmetricMaximal f x + symmetricMaximal g x := by
      unfold symmetricMaximal
      refine iSup_le fun n => ?_
      rw [symmetricPartialSum_add hf hg]
      refine (ENNReal.ofReal_le_ofReal
        (norm_add_le (symmetricPartialSum f n x) (symmetricPartialSum g n x))).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add (le_iSup (fun N => ENNReal.ofReal ‖symmetricPartialSum f N x‖) n)
        (le_iSup (fun N => ENNReal.ofReal ‖symmetricPartialSum g N x‖) n)
    refine (lintegral_mono h).trans ?_
    rw [lintegral_add_left (measurable_symmetricMaximal _), add_mul,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add ((lintegral_mono_set inter_subset_left).trans hFi)
      ((lintegral_mono_set inter_subset_right).trans hGi)

lemma HasMaxCost.rot {f j C} (h : HasMaxCost f j C)
    (c : ℂ) (hc : ‖c‖ = 1) : HasMaxCost (fun x => c * f x) j C := by
  simpa [HasMaxCost, symmetricMaximal_mul, hc] using h


theorem Period.RealGoodBound.goodBound (hb : Period.RealGoodBound) : GoodBound := by
  obtain ⟨C, hC, h⟩ := hb
  refine ⟨C+C+(C+C), by positivity, ?_⟩
  filter_upwards [h] with j hj
  intro f hf ha he
  let f₀ := hf.aestronglyMeasurable.mk f
  let g (x : Torus) := if ‖f₀ x‖ ≤ Real.exp ((2:ℝ)^j) then f₀ x else 0
  have hf₀ : Measurable f₀ := hf.aestronglyMeasurable.measurable_mk
  have hg : Measurable g :=
    Measurable.ite (measurableSet_le hf₀.norm measurable_const) hf₀ measurable_const
  have hfg : f =ᵐ[circleMeasure] g := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, he] with x hx hx'
    change f x = f₀ x at hx
    simp only [g, ← hx, hx', ite_true, if_true]
  have hgb (x : Torus) : ‖g x‖ ≤ Real.exp ((2:ℝ)^j) := by
    dsimp only [g]
    split_ifs with HH
    · exact HH
    · rw [norm_zero]; positivity
  have hgi : Integrable g circleMeasure := hf.congr hfg
  have hgm : (∫ x, ‖g x‖ ∂circleMeasure) ≤ 1 :=
    (integral_congr_ae (hfg.symm.fun_comp (‖·‖))).le.trans ha
  have hpart (w : Torus → ℝ) (hw : Measurable w)
      (hw0 : ∀ x, 0 ≤ w x) (hwn : ∀ x, w x ≤ ‖g x‖) :
      HasMaxCost (fun x => (w x : ℂ)) j C ∧
        Integrable (fun x => (w x : ℂ)) circleMeasure := by
    have hc : Measurable (fun x => (w x : ℂ)) := Complex.continuous_ofReal.measurable.comp hw
    have hwi : Integrable w circleMeasure := Integrable.of_bound hw.aestronglyMeasurable _
      (ae_of_all _ (fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hw0 x)] using
          (hwn x).trans (hgb x)))
    have hwci : Integrable (fun x => (w x : ℂ)) circleMeasure :=
      Integrable.of_bound hc.aestronglyMeasurable _ (ae_of_all _ (fun x => by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 x)] using
          (hwn x).trans (hgb x)))
    have hm : (∫ x, (w ∘ circle) x ∂μ₁) ≤ 1 := by
      simp only [Function.comp_apply, ← integral_map (f:=w)
        measurable_circle.aemeasurable hw.aestronglyMeasurable, map_circle_volume]
      exact (integral_mono hwi hgi.norm hwn).trans hgm
    obtain ⟨G,hG,hsize,hInt⟩ := hj (w ∘ circle) (hw.comp measurable_circle)
      (fun x => congrArg w (periodic_circle x))
      (fun x => hw0 _) hm (fun x => (hwn _).trans (hgb _))
    exact ⟨cost_transfer _ hc j C G hG hsize hInt, hwci⟩
  have hdiff (w : Torus → ℝ) (hw : Measurable w) (hwn : ∀ x, |w x| ≤ ‖g x‖) :
      HasMaxCost (fun x => (w x : ℂ)) j (C+C) ∧
        Integrable (fun x => (w x : ℂ)) circleMeasure := by
    obtain ⟨hp, hpi⟩ := hpart (fun x => max 0 (w x)) (measurable_const.max hw) (fun x => le_max_left _ _)
      (fun x => max_le (norm_nonneg _) ((abs_le.mp (hwn x)).2))
    obtain ⟨hn, hni⟩ := hpart (fun x => max 0 (-w x)) (measurable_const.max hw.neg)
      (fun x => le_max_left _ _) (fun x => max_le (norm_nonneg _) (by have := (abs_le.mp (hwn x)).1; linarith))
    rw [show (fun x => (w x : ℂ)) = (fun x => ((max 0 (w x) : ℝ) : ℂ))
          + (fun x => (-1:ℂ) * ((max 0 (-w x) : ℝ) : ℂ)) by
      ext1 x
      rcases le_total 0 (w x) with hwx| hwx
      · simp [hwx]
      · simp [hwx]]
    exact ⟨hp.add (hn.rot _ (by simp)) hpi (hni.const_mul _) hC hC, hpi.add (hni.const_mul _)⟩
  obtain ⟨hr, hri⟩ := hdiff (fun x => (g x).re)
    (Complex.continuous_re.measurable.comp hg) (fun x => Complex.abs_re_le_norm _)
  obtain ⟨hi, hii⟩ := hdiff (fun x => (g x).im)
    (Complex.continuous_im.measurable.comp hg) (fun x => Complex.abs_im_le_norm _)
  have H : HasMaxCost g j (C+C+(C+C)) := by
    have H := hr.add (hi.rot Complex.I (by simp)) hri (hii.const_mul Complex.I)
      (by linarith) (by linarith)
    convert H using 1
    all_goals try with_reducible_and_instances rfl
    ext1 x
    rw [Pi.add_apply, mul_comm, Complex.re_add_im]
  have eq : symmetricMaximal f = symmetricMaximal g := by
    ext1 x
    simp only [symmetricMaximal, symmetricPartialSum_congr_ae hfg]
  rw [eq]
  exact H

end FourierLLogL

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Interval
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal _root_.OAI.FourierLLogL.Period.origins_fin _root_.OAI.FourierLLogL.Period.scales_fin _root_.OAI.FourierLLogL.Period.window_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

section segment
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma seg_eq_interval (f : ℝ → E) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Ico a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_set
  exact Ico_ae_eq_Ioc

lemma seg_translate_scale (f : ℝ → E) (d : ℝ) {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) :
    (∫ x in Ico a b, f (d + c*x)) = c⁻¹ • ∫ x in Ico (d+c*a) (d+c*b), f x := by
  rw [seg_eq_interval _ hab, intervalIntegral.integral_comp_add_mul f hc.ne',
    seg_eq_interval _ (by gcongr)]

lemma seg_translate_scale_rev (f : ℝ → E) (d : ℝ) {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) :
    (∫ x in Ico a b, f (d - c*x)) = c⁻¹ • ∫ x in Ico (d-c*b) (d-c*a), f x := by
  simp only [sub_eq_add_neg, ← neg_mul]
  rw [seg_eq_interval _ hab, intervalIntegral.integral_comp_add_mul f (neg_ne_zero.mpr hc.ne'),
    seg_eq_interval _ (by nlinarith : d + (-c)*b ≤ d + (-c)*a),
    intervalIntegral.integral_symm, inv_neg]
  simp

lemma mean_translate_scale (f : ℝ → E) (d : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ x, f (d + c*x) ∂μ₁) = c⁻¹ • ∫ x in Ico d (d+c), f x := by
  simpa [μ₁, unitInt] using
    seg_translate_scale f d (by norm_num : (0:ℝ) ≤ 1) hc

lemma seg_period_unit (f : ℝ → E) (hf : Periodic f 1) (a : ℝ) :
    (∫ x in Ico a (a+1), f x) = ∫ x, f x ∂μ₁ := by
  rw [seg_eq_interval _ (by linarith), hf.intervalIntegral_add_eq a 0,
    μ₁, unitInt, seg_eq_interval _ (by linarith)]
  simp

lemma seg_period_int (f : ℝ → E) (hf : Periodic f 1)
    (hfi : ∀ a b, IntervalIntegrable f volume a b) (a : ℝ) (k : ℕ) :
    (∫ x in Ico a (a+k), f x) = k • ∫ x, f x ∂μ₁ := by
  rw [seg_eq_interval _ (by simp : a ≤ a+(k:ℝ)), ← seg_period_unit f hf a,
    seg_eq_interval _ (by linarith)]
  simpa using hf.intervalIntegral_add_zsmul_eq (k:ℤ) a hfi

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] in
lemma seg_integrable (f : ℝ → E) (h : Measurable f) (B : ℝ) (a b : ℝ)
    (hB : ∀ x ∈ Ico a b, ‖f x‖ ≤ B) :
    IntegrableOn f (Ico a b) := by
  exact Integrable.of_bound h.aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Ico).mono hB)

omit [NormedSpace ℝ E] in
lemma interval_integrable (f : ℝ → E) (h : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B)
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  ⟨Integrable.of_bound h.aestronglyMeasurable B (ae_of_all _ hB),
    Integrable.of_bound h.aestronglyMeasurable B (ae_of_all _ hB)⟩

end segment

lemma density_short (ρ : ℝ → ℝ) (hρ : Measurable ρ) (hp : Periodic ρ 1)
    (h0 : ∀ x, 0 ≤ ρ x) (B : ℝ) (hb : ∀ x, ρ x ≤ B)
    (hm : (∫ x, ρ x ∂μ₁) ≤ 1) (a s : ℝ) (hs : s ≤ 1) :
    (∫ x in Ico a (a+s), ρ x) ≤ 1 := by
  have hsub : Ico a (a+s) ⊆ Ico a (a+1) := Ico_subset_Ico_right (by gcongr)
  apply le_trans (b := ∫ x in Ico a (a+1), ρ x)
  · exact setIntegral_mono_set
      (seg_integrable _ hρ B _ _ (fun x _ => by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using hb x))
      (ae_of_all _ h0) (ae_of_all _ (fun _ hx => hsub hx))
  · rwa [seg_period_unit _ hp]

/-- One good set works for *all* offsets and dilations of the grids. -/
theorem density_good_set (ρ : ℝ → ℝ) (hρ : Measurable ρ) (hp : Periodic ρ 1)
    (h0 : ∀ x, 0 ≤ ρ x) (B : ℝ) (hb : ∀ x, ρ x ≤ B)
    (hm : (∫ x, ρ x ∂μ₁) ≤ 1) (D : ℝ) (hD : 0 < D) :
    ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ unitInt ∧
      μ₁ Gᶜ ≤ ENNReal.ofReal (64 / D) ∧
      ∀ x ∈ G, ∀ (a s : ℝ), 0 < s → s ≤ 1 → x ∈ Ico a (a+s) →
        (∫ y in Ico a (a+s), ρ y) ≤ D*s := by
  let W (p : ℝ × ℝ) := Metric.ball p.1 p.2
  let T : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ 1 ∧ W p ⊆ Ico (-4) 4 ∧
    D*p.2 < ∫ y in W p, ρ y}
  let A := ⋃ p ∈ T, W p
  have hWo (p) : IsOpen (W p) := Metric.isOpen_ball
  have hAo : IsOpen A := isOpen_iUnion fun p => isOpen_iUnion fun _ => hWo p
  obtain ⟨V,hVT,hdis,hV⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball T Prod.fst Prod.snd
      1 (fun p h => h.2.1) 4 (by norm_num)
  have cnt : V.Countable := PairwiseDisjoint.countable_of_isOpen (s:=W) hdis
    (fun p _ => hWo p) fun p hp => ⟨p.1, Metric.mem_ball_self (hVT hp).1⟩
  have hv (p) : ‖ρ p‖ ≤ B := by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 p)] using hb p
  have hi : IntegrableOn ρ (Ico (-4:ℝ) 4) :=
    seg_integrable _ hρ B _ _ (fun p _ => hv p)
  have hneg : (∫ x in Ico (-4:ℝ) 4, ρ x) ≤ 8 := by
    have HH := seg_period_int ρ hp (interval_integrable ρ hρ B hv) (-4) 8
    norm_num at HH
    rw [HH]
    linarith
  let ρ' (y : ℝ) := ENNReal.ofReal (ρ y)
  have hi' : (∫⁻ x in Ico (-4:ℝ) 4, ρ' x) ≤ ENNReal.ofReal 8 := by
    dsimp only [ρ']
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
    exact ENNReal.ofReal_le_ofReal hneg
  have hcov : A ⊆ ⋃ p ∈ V, Metric.ball p.1 (4 * p.2) := by
    refine iUnion₂_subset fun p hp => ?_
    obtain ⟨q,hq,hpq⟩ := hV p hp
    exact fun x hx => mem_iUnion₂.mpr ⟨q,hq,hpq hx⟩
  have hsingle (p : ℝ × ℝ) (hp : p ∈ V) :
      volume (Metric.ball p.1 (4 * p.2)) ≤ ENNReal.ofReal (8 / D) * ∫⁻ x in W p, ρ' x := by
    have hp' := hVT hp
    rw [Real.volume_ball, ← ofReal_integral_eq_lintegral_ofReal (hi.mono_set hp'.2.2.1)
      (ae_of_all _ h0), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := hp'.2.2.2
    calc
      _ = 8 / D * (D * p.2) := by field_simp <;> ring
      _ ≤ _ := by gcongr
  have : Countable V := cnt.to_subtype
  have htot : volume A ≤ ENNReal.ofReal (64 / D) := by
    refine ((measure_mono hcov).trans (measure_biUnion_le volume cnt _)).trans
      ((ENNReal.tsum_le_tsum (fun i : V => hsingle i.val i.property)).trans ?_)
    rw [ENNReal.tsum_mul_left]
    have hlim : (∑' p : V, ∫⁻ x in W p, ρ' x) ≤ ENNReal.ofReal 8 := by
      rw [← lintegral_iUnion]
      · refine le_trans (lintegral_mono_set (iUnion_subset (fun (p : V) => ?_))) hi'
        exact (hVT p.property).2.2.1
      · exact fun p => (hWo p).measurableSet
      · exact fun i j h => hdis i.property j.property (fun e => h (Subtype.ext e))
    refine (mul_le_mul_right hlim _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 / D)]
    ring_nf
  refine ⟨unitInt \ A, measurable_unitInt.diff hAo.measurableSet, sdiff_subset, ?_, ?_⟩
  · rw [μ₁, Measure.restrict_apply (measurable_unitInt.diff hAo.measurableSet).compl]
    exact (measure_mono (by grind : ((unitInt \ A)ᶜ ∩ unitInt) ⊆ A)).trans htot
  · intro x hx a s hs hs' hxs
    by_contra hn
    let p := (a+s/2,s)
    have hsub : Ico a (a+s) ⊆ W p := by
      intro y hy
      rcases hy with ⟨h1,h2⟩
      simp only [W, p, Real.ball_eq_Ioo, mem_Ioo]
      constructor <;> linarith
    have hsub' : W p ⊆ Ico (-4:ℝ) 4 := by
      intro y hy
      simp only [W,p,Real.ball_eq_Ioo, mem_Ioo] at hy
      rcases hx.1 with ⟨h1,h2⟩
      rcases hxs with ⟨h3,h4⟩
      constructor <;> linarith [hy.1, hy.2]
    have hp : p ∈ T := ⟨hs, hs', hsub', lt_of_lt_of_le (lt_of_not_ge hn)
      (setIntegral_mono_set (hi.mono_set hsub') (ae_of_all _ h0)
       (ae_of_all _ (fun _ h => hsub h)))⟩
    exact hx.2 (mem_iUnion₂.mpr ⟨p,hp,hsub hxs⟩)

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Haar
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Delayed Haar shifts on real intervals -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

lemma measurableH : Measurable haarH :=
  (measurable_const.indicator measurableSet_Ico).sub (measurable_const.indicator measurableSet_Ico)

lemma measurableG : Measurable haarG :=
  (measurableH.comp (measurable_const.mul measurable_id)).sub
    (measurableH.comp ((measurable_const.mul measurable_id).sub measurable_const))

lemma H_of_left {x : ℝ} (hx : x ∈ Ico (0:ℝ) (1/2)) : haarH x = 1 := by
  have : x ∉ Ico (1/2:ℝ) 1 := fun h => (not_lt_of_ge h.1) hx.2
  rw [haarH, Pi.sub_apply, indicator_of_mem hx, indicator_of_notMem this, sub_zero]

lemma H_of_right {x : ℝ} (hx : x ∈ Ico (1/2:ℝ) 1) : haarH x = -1 := by
  have : x ∉ Ico (0:ℝ) (1/2) := fun h => (not_lt_of_ge hx.1) h.2
  rw [haarH, Pi.sub_apply, indicator_of_notMem this, indicator_of_mem hx, zero_sub]

lemma H_outside {x : ℝ} (hx : x ∉ unitInt) : haarH x = 0 := by
  have h1 : x ∉ Ico (0:ℝ) (1/2) := fun h => hx ⟨h.1,h.2.trans (by norm_num)⟩
  have h2 : x ∉ Ico (1/2:ℝ) 1 := fun h => hx ⟨le_trans (by norm_num : (0:ℝ)≤1/2) h.1,h.2⟩
  rw [haarH, Pi.sub_apply, indicator_of_notMem h1, indicator_of_notMem h2, sub_zero]

lemma H_bound (x : ℝ) : |haarH x| ≤ 1 := by
  by_cases hx : x ∈ unitInt
  · rcases lt_or_ge x (1/2) with h|h
    · rw [H_of_left ⟨hx.1,h⟩]; simp
    · rw [H_of_right ⟨h,hx.2⟩]; simp
  · simp [H_outside hx]

lemma G_outside {x : ℝ} (hx : x ∉ unitInt) : haarG x = 0 := by
  have h1 : 2*x ∉ unitInt := by
    rintro ⟨h1,h2⟩
    exact hx ⟨by linarith, by linarith⟩
  have h2 : 2*x - 1 ∉ unitInt := by
    rintro ⟨h1,h2⟩
    exact hx ⟨by linarith, by linarith⟩
  simp [haarG,H_outside h1,H_outside h2]

lemma G_bound (x : ℝ) : |haarG x| ≤ 1 := by
  by_cases hx : 2*x ∈ unitInt
  · have hx' : 2*x-1 ∉ unitInt := by
      intro h
      linarith [hx.2,h.1]
    simpa [haarG,H_outside hx'] using H_bound (2*x)
  · simpa [haarG,H_outside hx] using H_bound (2*x-1)

lemma side_le (n : ℕ) : side n ≤ 1 := by unfold side; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma pow_mul_side (n : ℕ) : (2:ℝ)^n * side n = 1 := by rw [side, ← mul_pow]; norm_num

lemma side_succ (n : ℕ) : side (n+1) = side n / 2 := by simp [side, pow_succ, div_eq_mul_inv]

lemma cell_in_top (a : ℝ) {s : ℝ} {n k : ℕ} (hs : 0 < s) (hk : k < 2^n) :
    box (lft a s n k) (s * side n) ⊆ box a s := by
  intro x hx
  rcases hx with ⟨h1,h2⟩
  constructor
  · refine le_trans ?_ h1
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos hs (side_pos _)).le)
  · refine lt_of_lt_of_le h2 ?_
    calc
      lft a s n k + s * side n = a + ((k+1:ℕ) : ℝ) * (s*side n) := by
        push_cast; unfold lft; ring
      _ ≤ a + ((2:ℝ)^n) * (s*side n) :=
        add_le_add_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.succ_le_of_lt hk)) (mul_pos hs (side_pos _)).le) _
      _ = a + s := by rw [mul_left_comm, pow_mul_side, mul_one]

lemma norm_mem_box {a s x : ℝ} (hs : 0 < s) :
    (x-a)/s ∈ unitInt ↔ x ∈ box a s := by
  unfold unitInt box
  simp only [mem_Ico, le_div_iff₀ hs, div_lt_iff₀ hs, one_mul, zero_mul]
  constructor
  · intro ⟨h1,h2⟩; constructor <;> linarith
  · intro ⟨h1,h2⟩; constructor <;> linarith

lemma jump_outside {a r x : ℝ} (hr : 0 < r) (hx : x ∉ box a r) (F) :
    jump F a r x = 0 := by simp only [jump, G_outside (mt (norm_mem_box hr).mp hx), zero_smul]

lemma shift_outside {a s x : ℝ} (hs : 0 < s) (hx : x ∉ box a s) (F J) :
    shift F a s J x = 0 := by
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun k hk => ?_
  exact jump_outside (mul_pos hs (side_pos _)) (fun H => hx (cell_in_top a hs
    (Finset.mem_range.mp hk) H)) _

lemma measurable_mod {ρ : ℝ → ℝ} (hρ : Measurable ρ) (u : ℝ) : Measurable (modρ ρ u) :=
  (Complex.continuous_ofReal.measurable.comp hρ).mul (phase_cont u).measurable

section meas
variable {X : Type*} [MeasurableSpace X] {A R O : X → ℝ}
    {F : ℝ → ℂ}

lemma measurable_jump_comp (hF : Measurable F) (ha : Measurable A) (hr : Measurable R)
    (ho : Measurable O) : Measurable fun x => jump F (A x) (R x) (O x) := by
  refine (measurableG.comp ((ho.sub ha).div hr)).smul ?_
  apply StronglyMeasurable.measurable
  unfold coeffH
  refine StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_)
  exact (measurableH.comp measurable_snd).smul (hF.comp
    ((ha.comp measurable_fst).add ((hr.comp measurable_fst).mul measurable_snd)))

lemma measurable_shift_comp (hF : Measurable F) (ha : Measurable A) (hr : Measurable R)
    (ho : Measurable O) (J : ℕ) : Measurable fun x => shift F (A x) (R x) J (O x) :=
  Finset.measurable_sum _ (fun _ _ => Finset.measurable_sum _ (fun _ _ =>
    measurable_jump_comp hF (ha.add (measurable_const.mul (hr.mul measurable_const)))
      (hr.mul measurable_const) ho))

lemma measurable_maxShift_comp {ρ : ℝ → ℝ} (hρ : Measurable ρ) (ha : Measurable A) (hr : Measurable R)
    (ho : Measurable O) (J) : Measurable fun x => maxShift ρ (A x) (R x) J (O x) :=
  Measurable.iSup (fun _ => (measurable_shift_comp (measurable_mod hρ _) ha hr ho J).norm.ennreal_ofReal)

end meas

lemma bounded_jump {F : ℝ → ℂ} (hf : Measurable F) (B : ℝ) (hb : ∀ x, ‖F x‖ ≤ B)
    (a r x : ℝ) : ‖jump F a r x‖ ≤ B := by
  have h (v : ℝ) : ‖haarH v • F (a+r*v)‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (H_bound _)).trans (hb _)
  have hm : Measurable (fun v => haarH v • F (a+r*v)) :=
    measurableH.smul (hf.comp (measurable_const.add (measurable_const.mul measurable_id)))
  rw [jump, norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (G_bound _)).trans
    ((norm_integral_le_integral_norm _).trans ?_)
  apply le_trans (b:= ∫ _, B ∂μ₁)
  · exact integral_mono (Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ h)).norm
      (integrable_const _) h
  · simp

lemma bounded_haarLayer {F : ℝ → ℂ} (hf : Measurable F) (B : ℝ) (hb : ∀ x, ‖F x‖ ≤ B)
    (a s : ℝ) (n : ℕ) (x : ℝ) : ‖haarLayer F a s n x‖ ≤ (2:ℝ)^n * B := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ ∈ Finset.range ((2:ℕ)^n), B)
  · exact Finset.sum_le_sum fun k _ => bounded_jump hf B hb _ _ _
  simp

lemma bounded_shift {F : ℝ → ℂ} (hf : Measurable F) (B : ℝ) (hb : ∀ x, ‖F x‖ ≤ B)
    (a s : ℝ) (J : ℕ) (x : ℝ) : ‖shift F a s J x‖ ≤ ∑ n ∈ Finset.range J, (2:ℝ)^n * B :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => bounded_haarLayer hf B hb _ _ _ _)

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Affine
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Changing the size and origin of the top interval -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

lemma phase_add (u x y : ℝ) :
    phase u (x + y) = phase u x * phase u y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_freq_add (u v x : ℝ) :
    phase (u+v) x = phase u x * phase v x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_mul_arg (u x y : ℝ) : phase u (x*y) = phase (u*x) y := by
  unfold phase; ring_nf

lemma norm_phase_sub (u x y : ℝ) :
    ‖phase u x - phase u y‖ ≤ |u| * (2*π* |x-y|) := by
  have heq : phase u x - phase u y = (phase u (x-y)-1) * phase u y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [heq, norm_mul, phase_unimod, mul_one]
  unfold phase
  have HH : ‖Complex.exp (Complex.I * ↑(u * (2*π*(x-y)))) - 1‖ ≤ ‖u*(2*π*(x-y))‖ :=
    Real.norm_exp_I_mul_ofReal_sub_one_le
  refine HH.trans ?_
  simp [Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]

lemma norm_mod {ρ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (u x : ℝ) :
    ‖modρ ρ u x‖ = ρ x := by
  simp only [modρ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 _),
    phase_unimod, mul_one]

lemma coeff_near {ρ : ℝ → ℝ} (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (B : ℝ) (hb : ∀ x, ρ x ≤ B)
    {u v a r x : ℝ} (hx : x ∈ box a r) (hu : |u-v| ≤ 1) :
    ‖coeffH (modρ ρ u) a r - phase (u-v) x * coeffH (modρ ρ v) a r‖ ≤
        density ρ a r * (2 * π * r) := by
  have h1 := hx.1
  have h2 := hx.2
  have hr : 0 < r := by linarith
  let w (t : ℝ) := a+r*t
  have hw : Measurable w := measurable_const.add (measurable_const.mul measurable_id)
  let F (u t : ℝ) := haarH t • modρ ρ u (w t)
  have hF (s : ℝ) : Integrable (F s) μ₁ := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable
      (measurableH.smul ((measurable_mod hρ s).comp hw))) B
    refine ae_of_all _ fun z => ?_
    change ‖haarH z • modρ ρ s (w z)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, norm_mod h0]
    exact (mul_le_of_le_one_left (h0 _) (H_bound z)).trans (hb _)
  let c := phase (u-v) x
  have ht (t) (ht : t ∈ unitInt) :
      ‖F u t - c * F v t‖ ≤ ρ (w t) * (2 * π * r) := by
    have heq : F u t = phase (u-v) (w t) * F v t := by
      dsimp only [F, modρ]
      nth_rw 1 [← sub_add_cancel u v]

      rw [phase_freq_add]
      simp only [Complex.real_smul]
      ring
    rw [heq, ← sub_mul, norm_mul]
    have hk : |w t - x| ≤ r := by
      rcases ht with ⟨t1,t2⟩
      dsimp [w]
      rw [abs_le]
      constructor <;> nlinarith
    calc
      ‖phase (u-v) (w t) - c‖ * ‖F v t‖ ≤ (2*π*r) * ρ (w t) :=
        mul_le_mul ((norm_phase_sub _ _ _).trans (by
          calc
            _ ≤ 1 * (2*π*r) := by gcongr
            _ = _ := one_mul _)) (by
              rw [show F v t = haarH t • modρ ρ v (w t) from rfl, norm_smul,
                Real.norm_eq_abs, norm_mod h0]
              exact mul_le_of_le_one_left (h0 _) (H_bound _))
          (norm_nonneg _) (by positivity)
      _ = _ := mul_comm _ _
  have hwi : Integrable (fun t => ρ (w t)) μ₁ :=
    Integrable.of_bound ((hρ.comp hw).aestronglyMeasurable) B
      (ae_of_all _ fun t => by
        change ‖ρ (w t)‖ ≤ B
        simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 _)] using hb _)
  change ‖(∫ t, F u t ∂μ₁) - c*(∫ t, F v t ∂μ₁)‖ ≤ (∫ t, ρ (w t) ∂μ₁)*_
  have hhcv : Integrable (fun t => c * F v t) μ₁ := (hF v).const_mul _
  rw [← integral_const_mul, ← integral_mul_const, ← integral_sub (hF u) hhcv]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae ((hF u).sub hhcv).norm (hwi.mul_const _)
      ((ae_restrict_mem measurable_unitInt).mono ht))

lemma cell_unique (a s : ℝ) (hs : 0 < s) (n : ℕ) {k l : ℕ} {x : ℝ}
    (hx : x ∈ box (lft a s n k) (s*side n))
    (hy : x ∈ box (lft a s n l) (s*side n)) : k = l := by
  have hr : 0 < s*side n := mul_pos hs (side_pos _)
  have key : ∀ k l : ℕ, k < l →
      lft a s n k + s*side n ≤ lft a s n l := by
    intro k l h
    have H : ((k:ℝ)+1) ≤ (l:ℝ) := by exact_mod_cast h
    unfold lft
    exact le_trans (by rw [add_mul]; simp [add_assoc] :
      a + (k:ℝ)*(s*side n) + s * side n ≤ a + ((k:ℝ)+1) * (s*side n))
      (add_le_add_right (mul_le_mul_of_nonneg_right H hr.le) _)
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · exact (not_lt_of_ge ((key k l h).trans hy.1)) hx.2
  · exact (not_lt_of_ge ((key l k h).trans hx.1)) hy.2

lemma shift_near_unit {ρ : ℝ → ℝ} (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (B : ℝ) (hb : ∀ x, ρ x ≤ B)
    {u v x D : ℝ} (J : ℕ) (hx : usable ρ 0 1 J D x) (hD : 0 ≤ D)
    (hu : |u-v| ≤ 1) :
    ‖shift (modρ ρ u) 0 1 J x‖ ≤ ‖shift (modρ ρ v) 0 1 J x‖ +
      D * (2 * π) * 2 := by
  let c := phase (u-v) x
  have hl (n : ℕ) (hn : n < J) : ‖haarLayer (modρ ρ u) 0 1 n x -
      c * haarLayer (modρ ρ v) 0 1 n x‖ ≤ D * (2 * π) * side n := by
    unfold haarLayer
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    let inP (k : ℕ) := x ∈ box (lft 0 1 n k) (1*side n)
    have hp : 0 < (1:ℝ)*side n := mul_pos zero_lt_one (side_pos n)
    by_cases h : ∃ k ∈ Finset.range (2^n), inP k
    · obtain ⟨k,hk,hxk⟩ := h
      rw [Finset.sum_eq_single k]
      · let a := lft 0 1 n k
        let r := 1 * side n
        change ‖haarG _ • coeffH _ a r - c * (haarG _ • coeffH _ a r)‖ ≤ _
        simp only [Complex.real_smul]
        rw [mul_left_comm c, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (G_bound _)).trans
          ((coeff_near hρ h0 B hb hxk hu).trans ?_)
        have Hk := hx n hn k (Finset.mem_range.mp hk) hxk
        refine (mul_le_mul_of_nonneg_right Hk (show 0 ≤ 2*π*(1*side n) by positivity)).trans ?_
        simp [mul_assoc]
      · intro l hl hlk
        have H : ¬ inP l := fun hh => hlk (cell_unique 0 1 zero_lt_one n hh hxk)
        rw [jump_outside hp H _, jump_outside hp H _]
        simp
      · intro h; exact (h hk).elim
    · rw [Finset.sum_eq_zero]
      · rw [norm_zero]; exact mul_nonneg (by positivity) (side_pos _).le
      · intro k hk
        have H : ¬ inP k := fun hh => h ⟨k,hk,hh⟩
        rw [jump_outside hp H _, jump_outside hp H _]
        simp
  have ht : ‖shift (modρ ρ u) 0 1 J x - c * shift (modρ ρ v) 0 1 J x‖ ≤ D*(2*π)*2 := by
    unfold shift
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n hn => hl n (Finset.mem_range.mp hn))).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
  have hh := norm_sub_norm_le (shift (modρ ρ u) 0 1 J x) (c * shift (modρ ρ v) 0 1 J x)
  rw [norm_mul, phase_unimod, one_mul] at hh
  linarith

lemma shift_pull (F : ℝ → ℂ) (a s : ℝ) (hs : 0 < s) (J : ℕ) (x : ℝ) :
    shift F a s J (a+s*x) = shift (fun y => F (a+s*y)) 0 1 J x := by
  unfold shift
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  let l := lft 0 1 n k
  have h1 : lft a s n k = a+s*l := by unfold l lft; ring
  rw [h1]
  unfold jump coeffH
  congr 2
  · dsimp only [l]
    field_simp
    all_goals ring
  all_goals
    simp_rw [show ∀ v : ℝ, a+s*l+(s*side n)*v = a+s*(l+(1*side n)*v) by intro v; ring]
    rfl

lemma shift_scale (F : ℝ → ℂ) (c : ℂ) (a s : ℝ) (J : ℕ) (x : ℝ) :
    shift (fun y => c * F y) a s J x = c * shift F a s J x := by
  unfold shift haarLayer
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  dsimp only [jump, coeffH]
  simp only [Complex.real_smul]
  simp_rw [mul_left_comm (↑(haarH _)) c, integral_const_mul]
  ring

lemma map_affine (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Measure.map (fun x : ℝ => a+s*x) volume = ENNReal.ofReal (s⁻¹) • volume := by
  rw [show (fun x : ℝ => a+s*x) = ((a+·) ∘ fun x : ℝ => s*x) from rfl]
  rw [← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hs.ne',
    Measure.map_smul]
  all_goals first
    | simp only [abs_of_pos (inv_pos.mpr hs), map_add_left_eq_self]
    | exact (measurable_const.add measurable_id).aemeasurable

lemma restrict_affine (a : ℝ) {s : ℝ} (hs : 0 < s) (G : Set ℝ) (hG : MeasurableSet G)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in G, f x) =
      ENNReal.ofReal s * ∫⁻ x in (fun y : ℝ => a+s*y) ⁻¹' G, f (a+s*x) := by
  let φ (x : ℝ) := a+s*x
  have hm : Measurable φ := by unfold φ; fun_prop
  have H : Measure.map φ (volume.restrict (φ ⁻¹' G)) =
      ENNReal.ofReal (s⁻¹) • volume.restrict G := by
    rw [← Measure.restrict_map hm hG, map_affine a hs, Measure.restrict_smul]
  change _ = ENNReal.ofReal s * ∫⁻ x in φ ⁻¹' G, f (φ x)
  rw [← lintegral_map hf hm, H, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

lemma cube_eventually :
    ∀ᶠ j : ℕ in atTop, ((j:ℝ)+1)^3 ≤ (8:ℝ) * 2^j := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 3
    (show (1:ℝ)<2 by norm_num)).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop 1] with j hj h
  change (j:ℝ)^3/(2:ℝ)^j < 1 at hj
  have hh := (div_lt_one (by positivity)).mp hj
  have H : (j:ℝ) + 1 ≤ 2 * (j:ℝ) := by exact_mod_cast (show j+1 ≤ 2*j by omega)
  calc
    _ ≤ (2*(j:ℝ))^3 := by gcongr
    _ ≤ 8*2^j := by rw [mul_pow]; linarith

theorem UnitTreeBound.affine (hunit : UnitTreeBound) : AffineTreeBound := by
  obtain ⟨C, hC, h⟩ := hunit
  refine ⟨C+8*(2*π)*2, by positivity, ?_⟩
  filter_upwards [h, cube_eventually] with j hj hcj
  intro ρ hρ hp h0 hm hB J G hG hGood a s hs hs'
  let φ (x : ℝ) := a+s*x
  let F (x : ℝ) := ρ (φ x)
  have hs0 : 0 < s := by linarith
  have hmφ : Measurable φ := by unfold φ; fun_prop
  have hF : Measurable F := hρ.comp hmφ
  let B := Real.exp ((2:ℝ)^j)
  let D := ((j:ℝ)+1)^3
  have hD : 0 ≤ D := by unfold D; positivity
  have hF0 (x) : 0 ≤ F x := h0 _
  have hFB (x) : F x ≤ B := hB _
  let Gt := G ∩ box a s
  have hbm : MeasurableSet (box a s) := measurableSet_Ico
  let H := φ ⁻¹' Gt
  have hH : MeasurableSet H := hmφ (hG.inter hbm)
  have hsub : H ⊆ unitInt := by
    intro x hx
    have ⟨h1,h2⟩ := (show φ x ∈ Gt from hx).2
    dsimp only [φ] at *
    constructor <;> nlinarith
  have hmF : (∫ x, F x ∂μ₁) ≤ 2 := by
    change (∫ x, ρ (a+s*x) ∂μ₁) ≤ 2
    rw [mean_translate_scale ρ a hs0, smul_eq_mul, ← div_eq_inv_mul]
    exact (div_le_iff₀ hs0).mpr ((density_short ρ hρ hp h0 B hB hm a s hs').trans (by linarith))
  have hu : ∀ x ∈ H, usable F 0 1 J D x := by
    intro x hx n _ k _ hk
    let l := lft 0 1 n k
    let r := (1:ℝ)*side n
    have hr : 0 < r := mul_pos zero_lt_one (side_pos _)
    have hrs := mul_pos hs0 hr
    change density F l r ≤ _
    have hgd := hGood _ ((show φ x ∈ Gt from hx).1) (φ l) (s*r) hrs
      (by simpa [r] using (show s * side n ≤ 1 from
        (mul_le_mul_of_nonneg_right hs' (side_pos n).le).trans
          (by simpa using side_le n)))
      (show φ x ∈ box (φ l) (s*r) by
        change l ≤ x ∧ x < l+r at hk
        change a+s*l ≤ a+s*x ∧ a+s*x < a+s*l+s*r
        constructor <;> nlinarith [hk.1,hk.2])
    change D*(s*r) ≥ _ at hgd
    change (∫ y, ρ (φ (l+r*y)) ∂μ₁) ≤ _
    simp_rw [show ∀ y, φ (l+r*y) = φ l + (s*r)*y by intro y; unfold φ; ring,
      mean_translate_scale ρ (φ l) hrs]
    rw [smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hrs]
    exact hgd
  have htrans (x : ℝ) (hx : x ∈ H) :
      maxShift ρ a s J (φ x) ≤ maxShift F 0 1 J x + ENNReal.ofReal (D*(2*π)*2) := by
    refine iSup_le fun n => ?_
    let u := (n:ℝ)*s
    let k := ⌊u⌋
    have heq (y : ℝ) : modρ ρ (n:ℝ) (a+s*y) = phase n a * modρ F u y := by
      unfold modρ
      rw [phase_add, phase_mul_arg]
      dsimp only [F,φ,u]
      ring
    change ENNReal.ofReal ‖shift _ _ _ _ (a+s*x)‖ ≤ _
    simp_rw [shift_pull _ a s hs0, heq, shift_scale, norm_mul, phase_unimod, one_mul]
    have hnear : |u-(k:ℝ)| ≤ 1 :=
      abs_le.mpr (by have := Int.floor_le u; have := Int.lt_floor_add_one u; dsimp only [k]; constructor <;> linarith)
    refine (ENNReal.ofReal_le_ofReal (shift_near_unit hF hF0 B hFB J (hu _ hx) hD hnear)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add_left (le_iSup (fun n : ℤ =>
      ENNReal.ofReal ‖shift (modρ F n) 0 1 J x‖) k) _
  let Z := maxShift ρ a s J
  have hZ : Measurable Z :=
    measurable_maxShift_comp hρ measurable_const measurable_const measurable_id _
  have hz (x) (hx : x ∉ box a s) : Z x = 0 := by
    unfold Z maxShift; simp only [shift_outside hs0 hx, norm_zero, ENNReal.ofReal_zero, iSup_const]
  have hiG : (∫⁻ x in G, Z x) = ∫⁻ x in Gt, Z x := by
    rw [← lintegral_indicator hG, ← lintegral_indicator (hG.inter hbm)]
    exact lintegral_congr (fun x => by
      by_cases hx : x ∈ box a s <;> by_cases hy : x ∈ G <;> simp_all only [
        mem_inter_iff, not_false_eq_true, and_self, and_false, false_and,
        indicator_of_mem, indicator_of_notMem])
  change (∫⁻ x in G, Z x) ≤ _
  rw [hiG, restrict_affine a hs0 Gt (hG.inter hbm) Z hZ]
  change ENNReal.ofReal s * ∫⁻ x in H, Z (φ x) ≤ _
  have hmH := hj F hF hF0 hmF hFB J H hH hsub hu
  refine le_trans (b := ∫⁻ x in H, Z (φ x)) (mul_le_of_le_one_left zero_le
    (by simpa using ENNReal.ofReal_le_ofReal hs')) ?_
  refine (lintegral_mono_ae ((ae_restrict_mem hH).mono htrans)).trans ?_
  rw [lintegral_add_right _ measurable_const]
  have Hvol : volume H ≤ 1 := (measure_mono hsub).trans (by simp [unitInt])
  have Hbound : (∫⁻ _ : ℝ in H, ENNReal.ofReal (D*(2*π)*2)) ≤ ENNReal.ofReal (D*(2*π)*2) := by
    simp only [setLIntegral_const]
    exact mul_le_of_le_one_right zero_le Hvol
  refine (add_le_add hmH Hbound).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul]
  apply add_le_add_right
  calc
    _ ≤ ((8:ℝ)*2^j)*(2*π)*2 := by gcongr
    _ = _ := by ring

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Grid
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
attribute [-simp] _root_.OAI.FourierLLogL.Dyadic.phaseChar_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The finite spatial model -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Dyadic
open Period
noncomputable section

lemma chi_cast {M : ℕ} (n : ℤ) (x : Grid M) : chi (n:Grid M) x = phase n (pos x) := by
  unfold chi
  have heq : (n:Grid M)*x = ((n*(x.val:ℤ):ℤ):Grid M) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [heq, ZMod.stdAddChar_coe, phase, pos, side]
  congr 1
  push_cast
  simp only [div_eq_mul_inv, ← inv_pow] <;> ring

namespace Node

theorem len_pos (p : Node) : 0 < p.len := side_pos _

lemma cells_sub {p : Node} (hp : p.valid) : p.cells ⊆ unitInt := by
  simpa [lft, unitInt, cells, a, len, box] using cell_in_top 0 zero_lt_one hp

lemma cells_dis {n k l : ℕ} (h : k ≠ l) :
    Disjoint (cells ⟨n,k⟩) (cells ⟨n,l⟩) := by
  rw [Set.disjoint_left]
  intro x hx hy
  apply h
  apply cell_unique 0 1 zero_lt_one n (x:=x)
  all_goals simpa only [lft,one_mul,zero_add]


lemma len_L (p : Node) : p.L.len = p.len/2 := side_succ _
lemma len_R (p : Node) : p.R.len = p.len/2 := side_succ _

lemma a_L (p : Node) : p.L.a = p.a := by
  unfold a
  rw [len_L]
  dsimp only [L]
  push_cast <;> ring

lemma a_R (p : Node) : p.R.a = p.a+p.len/2 := by
  unfold a
  rw [len_R]
  dsimp only [R]
  push_cast <;> ring

lemma cells_L (p : Node) : p.L.cells = Ico p.a (p.a+p.len/2) := by rw [cells, len_L, a_L, box]
lemma cells_R (p : Node) : p.R.cells = Ico (p.a+p.len/2) (p.a+p.len) := by
  rw [cells,len_R,a_R,box]
  ring_nf

lemma cells_split (p : Node) : p.cells = p.L.cells ∪ p.R.cells := by
  rw [cells_L,cells_R,Ico_union_Ico_eq_Ico (by linarith [p.len_pos]) (by linarith [p.len_pos])]
  rfl

lemma valid_L (p : Node) : p.L.valid ↔ p.valid := by
  unfold L valid; simp; omega
lemma valid_R (p : Node) : p.R.valid ↔ p.valid := by
  unfold R valid; simp; omega

lemma arg_mem (p : Node) (x : ℝ) : p.normarg x ∈ unitInt ↔ x ∈ p.cells :=
  norm_mem_box p.len_pos

lemma argL_eq (p : Node) (x : ℝ) : p.L.normarg x = 2*p.normarg x := by
  rw [normarg, a_L,len_L,normarg]
  ring
lemma argR_eq (p : Node) (x : ℝ) : p.R.normarg x = 2*p.normarg x - 1 := by
  rw [normarg, a_R,len_R,normarg]
  have H := p.len_pos
  field_simp <;> ring

lemma Gi_eq (p : Node) (x : ℝ) : p.Gi x = p.L.Hi x - p.R.Hi x := by
  rw [Hi,Hi, argL_eq, argR_eq]; rfl

lemma Hi_L (p : Node) {x : ℝ} (hx : x ∈ p.L.cells) : p.Hi x = 1 := by
  rw [← arg_mem, argL_eq] at hx
  apply H_of_left
  constructor <;> linarith [hx.1,hx.2]

lemma Hi_R (p : Node) {x : ℝ} (hx : x ∈ p.R.cells) : p.Hi x = -1 := by
  rw [← arg_mem, argR_eq] at hx
  apply H_of_right
  constructor <;> linarith [hx.1,hx.2]

lemma Hi_out (p : Node) {x : ℝ} (hx : x ∉ p.cells) : p.Hi x = 0 := by
  rw [← arg_mem] at hx
  exact H_outside hx

end Node

open Node

lemma pos_mem {M : ℕ} (x : Grid M) : pos x ∈ atom x :=
  ⟨le_refl (pos x), lt_add_of_pos_right (pos x) (side_pos M)⟩

lemma atom_sub {M : ℕ} (x : Grid M) : atom x ⊆ unitInt :=
  cells_sub (ZMod.val_lt _)

lemma atom_disjoint {M : ℕ} : Pairwise (fun x y : Grid M => Disjoint (atom x) (atom y)) := by
  intro x y h
  apply cells_dis
  intro he
  have H := congrArg (fun n : ℕ => (n:Grid M)) he
  exact h (by simpa using H)

lemma atom_measurable {M : ℕ} (x : Grid M) : MeasurableSet (atom x) := measurableSet_Ico

lemma atom_volume {M : ℕ} (x : Grid M) : volume (atom x) = ENNReal.ofReal (side M) := by
  change volume (Ico (pos x) (pos x+side M)) = _
  simp

lemma atom_partition (M : ℕ) : unitInt = ⋃ x : Grid M, atom x := by
  apply Subset.antisymm _ (iUnion_subset atom_sub)
  intro x hx
  obtain ⟨p,hp,hi,hxp⟩ :
      ∃ p : Node, p.valid ∧ p.lev = M ∧ x ∈ p.cells := by
    induction M with
    | zero =>
      refine ⟨root,by simp [valid,root], rfl, ?_⟩
      simpa [root,cells,box, len,side,a,unitInt] using hx
    | succ M ih =>
      obtain ⟨p,hv,hM,hx⟩ := ih
      rw [cells_split] at hx
      exact hx.elim (fun h => ⟨p.L,p.valid_L.mpr hv,congrArg Nat.succ hM,h⟩)
        (fun h => ⟨p.R,p.valid_R.mpr hv,congrArg Nat.succ hM,h⟩)
  refine mem_iUnion.mpr ⟨(p.ix:Grid M),?_⟩
  obtain ⟨n,k⟩ := p
  cases hi
  change x ∈ cells ⟨_, ((k:Grid _).val)⟩
  rwa [ZMod.val_natCast_of_lt hp]

/-- Every atom fully inside/out of a coarser dyadic cell. -/
lemma coarse_const {p q : Node} (h : p.lev ≤ q.lev) {x y : ℝ}
    (hx : x ∈ q.cells) (hy : y ∈ q.cells) : x ∈ p.cells ↔ y ∈ p.cells := by
  suffices HH : ∀ n : ℕ, ∀ q : Node, q.lev = p.lev+n →
      x ∈ q.cells → y ∈ q.cells → (x ∈ p.cells ↔ y ∈ p.cells) by
    exact HH (q.lev - p.lev) q (by omega) hx hy
  intro n
  induction n with
  | zero =>
    rintro ⟨l,k⟩ hl hx hy
    obtain ⟨m,r⟩ := p
    simp only [Nat.add_zero] at hl
    subst l
    by_cases H : r = k
    · subst r; exact iff_of_true hx hy
    · have Hd := Set.disjoint_left.mp (cells_dis (n:=m) H)
      exact iff_of_false (fun hh => Hd hh hx) (fun hh => Hd hh hy)
  | succ n ih =>
    rintro ⟨l,k⟩ hl hx hy
    let r : Node := ⟨p.lev+n,k/2⟩
    have hs : cells ⟨l,k⟩ ⊆ r.cells := by
      have heq : (⟨l,k⟩:Node) = r.L ∨ (⟨l,k⟩:Node) = r.R := by
        simp only [r,L,R,Node.mk.injEq]
        change l = p.lev+(n+1) at hl
        omega
      rw [cells_split r]
      exact heq.elim (fun e => e ▸ subset_union_left) (fun e => e ▸ subset_union_right)
    exact ih r rfl (hs hx) (hs hy)

lemma atom_iff_coarse {M : ℕ} (p : Node) (h : p.lev ≤ M) {y : Grid M} {x : ℝ}
    (hx : x ∈ atom y) : x ∈ p.cells ↔ y ∈ p.block M :=
  coarse_const (q:=vertex y) h hx (pos_mem y)

lemma Hi_const {p q : Node} (h : p.lev+1 ≤ q.lev) {x y : ℝ} (hx : x ∈ q.cells)
    (hy : y ∈ q.cells) : p.Hi x = p.Hi y := by
  by_cases hp : x ∈ p.cells
  · rw [cells_split] at hp
    exact hp.elim (fun hh => (p.Hi_L hh).trans
        (p.Hi_L ((coarse_const (p:=p.L) h hx hy).mp hh)).symm)
      (fun hh => (p.Hi_R hh).trans (p.Hi_R ((coarse_const (p:=p.R) h hx hy).mp hh)).symm)
  · rw [p.Hi_out hp, p.Hi_out (mt (coarse_const (p:=p) (by omega) hy hx).mp hp)]

lemma Gi_const {p q : Node} (h : p.lev+2 ≤ q.lev) {x y : ℝ} (hx : x ∈ q.cells)
    (hy : y ∈ q.cells) : p.Gi x = p.Gi y := by
  rw [Gi_eq,Gi_eq, Hi_const (p:=p.L) h hx hy, Hi_const (p:=p.R) h hx hy]

end
end FourierLLogL.Dyadic

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Lift
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal _root_.OAI.FourierLLogL.Period.origins_fin _root_.OAI.FourierLLogL.Period.scales_fin _root_.OAI.FourierLLogL.Period.window_fin
attribute [-simp] _root_.OAI.FourierLLogL.Dyadic.phaseChar_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Reduction to the finite grid -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Dyadic
open Period Node
noncomputable section

lemma expU_mono {M : ℕ} {f g : Grid M → ℝ} (h : ∀ y, f y ≤ g y) :
    expU f ≤ expU g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => h y)) (side_pos _).le

lemma avg_mono {M : ℕ} (p : Node) {f g : Grid M → ℝ} (h : ∀ y ∈ p.block M, f y ≤ g y) :
    p.avg f ≤ p.avg g := by
  apply mul_le_mul_of_nonneg_left (expU_mono ?_) (inv_pos.mpr p.len_pos).le
  intro y
  by_cases hy : y ∈ p.block M
  · simpa [hy] using h y hy
  · simp [hy]

lemma atom_volume_real {M : ℕ} (x : Grid M) : volume.real (atom x) = side M := by
  rw [measureReal_def, atom_volume, ENNReal.toReal_ofReal (side_pos M).le]

section E
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma expU_liftGrid (M : ℕ) (f : ℝ → E) (hf : Integrable f μ₁) :
    expU (liftGrid M f) = ∫ x, f x ∂μ₁ := by
  have hi : IntegrableOn f (⋃ y : Grid M, atom y) := by rw [← atom_partition]; exact hf
  unfold expU liftGrid μ₁
  rw [atom_partition M, integral_iUnion atom_measurable atom_disjoint hi, tsum_fintype]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul, mul_inv_cancel₀ (side_pos M).ne', one_smul]

lemma liftGrid_ind {M : ℕ} (p : Node) (h : p.lev ≤ M) (f : ℝ → E) :
    liftGrid M (p.cells.indicator f) = (p.block M).indicator (liftGrid M f) := by
  ext y
  by_cases hy : y ∈ p.block M
  · rw [indicator_of_mem hy]
    unfold liftGrid
    congr 1
    exact setIntegral_congr_fun (atom_measurable y)
      (fun x hx => indicator_of_mem ((atom_iff_coarse p h hx).mpr hy) f)
  · rw [indicator_of_notMem hy, liftGrid, setIntegral_eq_zero_of_forall_eq_zero]
    · exact smul_zero _
    · exact fun x hx => indicator_of_notMem (mt (atom_iff_coarse p h hx).mp hy) f

lemma avg_liftGrid {M : ℕ} (f : ℝ → E) (hf : Integrable f μ₁)
    {p : Node} (hp : p.valid) (h : p.lev ≤ M) :
    p.avg (liftGrid M f) = p.len⁻¹ • ∫ x in p.cells, f x := by
  rw [avg, ← liftGrid_ind p h, expU_liftGrid, μ₁, setIntegral_indicator
    (show MeasurableSet p.cells from measurableSet_Ico), inter_eq_right.mpr (cells_sub hp)]
  exact hf.indicator measurableSet_Ico

lemma avg_smulHi_lift {M : ℕ} (f : ℝ → E) {p : Node} (hp : p.valid) (h : p.lev+1 ≤ M)
    (hF : Integrable (fun x => p.Hi x • f x) μ₁) :
    p.avg (fun y => p.Hi (pos y) • liftGrid M f y) =
      ∫ x, haarH x • f (p.a+p.len*x) ∂μ₁ := by
  have heq : (fun y => p.Hi (pos y) • liftGrid M f y) =
      liftGrid M (fun x => p.Hi x • f x) := by
    ext y
    unfold liftGrid
    rw [smul_comm, ← integral_smul]
    congr 1
    exact setIntegral_congr_fun (atom_measurable _) fun x hx =>
      congrArg (fun c : ℝ => c • f x) (Hi_const (p:=p) (q:=vertex y) h (pos_mem y) hx)
  rw [heq, avg_liftGrid _ hF hp (by omega),
    cells, box, ← mean_translate_scale (fun x => p.Hi x • f x) p.a p.len_pos]
  congr 1
  funext x
  rw [show p.Hi (p.a+p.len*x) = haarH x from congrArg haarH (by
    unfold normarg; field_simp [p.len_pos.ne'] <;> ring)]

lemma norm_expU_le {M : ℕ} (f : Grid M → E) : ‖expU f‖ ≤ expU (fun x => ‖f x‖) := by
  unfold expU
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (side_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (side_pos _).le

lemma norm_avg_le {M : ℕ} (p : Node) (f : Grid M → E) :
    ‖p.avg f‖ ≤ p.avg (fun x => ‖f x‖) := by
  unfold avg
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p.len_pos)]
  refine mul_le_mul_of_nonneg_left ((norm_expU_le _).trans ?_) (inv_pos.mpr p.len_pos).le
  apply expU_mono
  intro y; by_cases hy : y ∈ block p M <;> simp [hy]

lemma avg_sub {M : ℕ} (p : Node) (f g : Grid M → E) :
    p.avg (fun y => f y - g y) = p.avg f - p.avg g := by
  unfold avg expU
  simp_rw [indicator_sub, Finset.sum_sub_distrib, smul_sub]

variable [CompleteSpace E]

lemma liftGrid_const {M : ℕ} (c : E) (y : Grid M) :
    liftGrid M (fun _ => c) y = c := by
  rw [liftGrid, setIntegral_const, atom_volume_real, smul_smul,
    inv_mul_cancel₀ (side_pos _).ne', one_smul]


lemma avg_const {M : ℕ} {p : Node} (hp : p.valid) (h : p.lev ≤ M) (c : E) :
    p.avg (fun _ : Grid M => c) = c := by
  have heq := funext (liftGrid_const (M:=M) c)
  rw [← heq, avg_liftGrid (fun _ : ℝ => c) (integrable_const _) hp h, setIntegral_const]
  have hh : volume.real p.cells = p.len := by
    rw [cells,box, Real.volume_real_Ico_of_le (by linarith [p.len_pos])]
    ring
  rw [hh, smul_smul, inv_mul_cancel₀ p.len_pos.ne', one_smul]

end E

lemma lift_bounds {M : ℕ} {ρ : ℝ → ℝ} (hρ : Integrable ρ μ₁) (h0 : ∀ x, 0 ≤ ρ x)
    (B : ℝ) (hb : ∀ x, ρ x ≤ B) (y : Grid M) :
    0 ≤ liftGrid M ρ y ∧ liftGrid M ρ y ≤ B := by
  have hi : IntegrableOn ρ (atom y) := (show IntegrableOn ρ unitInt volume from hρ).mono_set (atom_sub y)
  have : IsFiniteMeasure (volume.restrict (atom y)) :=
    show IsFiniteMeasure (volume.restrict (Ico (pos y) (pos y+side M))) from inferInstance
  constructor
  · exact mul_nonneg (inv_pos.mpr (side_pos _)).le (integral_nonneg h0)
  · have H : (∫ x in atom y, ρ x) ≤ ∫ x in atom y, B :=
      integral_mono hi (integrable_const _) hb
    exact le_trans (mul_le_mul_of_nonneg_left H (inv_pos.mpr (side_pos _)).le)
      (liftGrid_const B y).le

lemma lift_shift {M : ℕ} (J : ℕ) (hJ : J+1 ≤ M) (f : ℝ → ℂ)
    (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) {y : Grid M} {x : ℝ} (hx : x ∈ atom y) :
    FinShift J (liftGrid M f) y = shift f 0 1 J x := by
  unfold FinShift shift haarLayer
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
  let p : Node := ⟨n,k⟩
  have hl : p.lev+2 ≤ M := by dsimp [p]; rw [Finset.mem_range] at hn; omega
  have hB' (x : ℝ) := H_bound (p.normarg x)
  have Hm : Measurable (p.Hi) := measurableH.comp (by unfold normarg; fun_prop)
  have Hi : Integrable (fun x => p.Hi x • f x) μ₁ :=
    Integrable.of_bound (Hm.smul hf).aestronglyMeasurable B (ae_of_all _ (fun x => by
      change ‖p.Hi x • f x‖ ≤ _
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (show ‖p.Hi x‖ ≤ 1 from hB' x)).trans (hb x)))
  rw [show lft 0 1 n k = p.a by simp [lft,p,a,len], one_mul]
  change FinJump p _ y = p.Gi x • _
  rw [FinJump, Gi_const (q:=vertex y) hl (pos_mem y) hx,
    avg_smulHi_lift f (Finset.mem_range.mp hk) (by omega) Hi]
  rfl


lemma lift_mod_error (M : ℕ) {ρ : ℝ → ℝ} (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (B : ℝ) (hb : ∀ x, ρ x ≤ B) (n : ℤ) (y : Grid M) :
    ‖liftGrid M (modρ ρ (n:ℝ)) y - finMod (liftGrid M ρ) (n:Grid M) y‖ ≤
      (B * |(n:ℝ)| * (2*π)) * side M := by
  rw [finMod, chi_cast]
  have : IsFiniteMeasure (volume.restrict (atom y)) :=
    show IsFiniteMeasure (volume.restrict (Ico (pos y) (pos y+side M))) from inferInstance
  let u : ℝ := n
  let q (x : ℝ) := (ρ x:ℂ) * phase u (pos y)
  let F := modρ ρ u
  let C := (B * |u| *(2*π))*side M
  have heq : (↑(liftGrid M ρ y) : ℂ) * phase u (pos y) = liftGrid M q y := by
    unfold liftGrid q
    rw [integral_mul_const, integral_complex_ofReal]
    simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  change ‖liftGrid M F y - _ * phase u (pos y)‖ ≤ C
  rw [heq]
  have HiF : IntegrableOn F (atom y) := Integrable.of_bound (measurable_mod hρ _).aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [norm_mod h0]; exact hb x)
  have Hiq : IntegrableOn q (atom y) :=
    Integrable.of_bound (((Complex.continuous_ofReal.measurable.comp hρ).mul measurable_const).aestronglyMeasurable) B (ae_of_all _ fun x => by
        change ‖q x‖ ≤ _
        unfold q
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 x),
          phase_unimod, mul_one] using hb x)
  have hh (x : ℝ) (hx : x ∈ atom y) : ‖F x - q x‖ ≤ C := by
    unfold F modρ q C
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    have hk : |x-pos y| ≤ side M := by
      change pos y ≤ x ∧ x < pos y+side M at hx
      rw [abs_le]; constructor <;> linarith [hx.1,hx.2,side_pos M]
    calc
      _ ≤ B*(|u| *(2*π*side M)) := mul_le_mul (hb x)
        ((norm_phase_sub u x _).trans (by gcongr)) (norm_nonneg _) ((h0 x).trans (hb x))
      _ = _ := by ring
  rw [liftGrid, liftGrid, ← smul_sub, ← integral_sub HiF Hiq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (side_pos M))]
  have H : ‖∫ x in atom y, F x - q x‖ ≤ ∫ _ in atom y, C :=
    (norm_integral_le_integral_norm _).trans (integral_mono_ae (HiF.sub Hiq).norm
      (integrable_const _) ((ae_restrict_mem (atom_measurable y)).mono hh))
  refine (mul_le_mul_of_nonneg_left H (inv_pos.mpr (side_pos M)).le).trans ?_
  rw [setIntegral_const, atom_volume_real, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (side_pos M).ne', one_mul]

lemma FinJump_error {M : ℕ} {f g : Grid M → ℂ} (B : ℝ)
    (h : ∀ x, ‖f x - g x‖ ≤ B) {p : Node} (hp : p.valid) (hl : p.lev ≤ M) (x : Grid M) :
    ‖FinJump p f x - FinJump p g x‖ ≤ B := by
  rw [FinJump, FinJump, ← smul_sub, ← avg_sub, norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (G_bound _)).trans
    ((norm_avg_le _ _).trans ?_)
  refine (avg_mono p (g:=fun _ => B) fun y _ => ?_).trans (avg_const hp hl B).le
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (H_bound _)).trans (h _)

lemma FinShift_error {M : ℕ} {f g : Grid M → ℂ} (B : ℝ)
    (h : ∀ x, ‖f x - g x‖ ≤ B) {J : ℕ} (hJ : J ≤ M) (x : Grid M) :
    ‖FinShift J f x - FinShift J g x‖ ≤ (∑ n ∈ Finset.range J, (2:ℝ)^n)*B := by
  unfold FinShift
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b:=∑ k ∈ Finset.range (2^n), B)
  · exact Finset.sum_le_sum (fun k hk => FinJump_error B h (Finset.mem_range.mp hk)
      ((Finset.mem_range.mp hn).le.trans hJ) _)
  simp


lemma usable_transfer {ρ : ℝ → ℝ} (hf : Integrable ρ μ₁) (D : ℝ)
    {M J : ℕ} (h : J ≤ M) {x : ℝ} (hx : usable ρ 0 1 J D x)
    {y : Grid M} (hy : x ∈ atom y) :
    finGood D J (liftGrid M ρ) y := by
  intro p hp hl hpy
  rw [avg_liftGrid ρ hf hp (hl.le.trans h)]
  have hx' : x ∈ p.cells := (atom_iff_coarse p (hl.le.trans h) hy).mpr hpy
  have H1 : lft 0 1 p.lev p.ix = p.a := by simp [lft,a,len]
  have H2 : 1*side p.lev = p.len := one_mul _
  have H := hx p.lev hl p.ix hp (by rwa [H1,H2])
  rw [H1,H2,density,mean_translate_scale _ _ p.len_pos] at H
  exact H

lemma expU_add_one (M : ℕ) (W : Grid M → ℝ) :
    expU (fun y => W y + 1) = expU W + 1 := by
  simp only [expU, Finset.sum_add_distrib, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, mul_add, Grid, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm (side M) ((2:ℝ)^M), pow_mul_side]

theorem GridBound.unitTreeBound (hgrid : GridBound) : UnitTreeBound := by
  obtain ⟨C,hC,h⟩ := hgrid
  refine ⟨C+1, by positivity,?_⟩
  filter_upwards [h] with j hj
  intro ρ hρ h0 hm hb J G hG hGu hD
  let B := Real.exp ((2:ℝ)^j)
  have hB : 0 ≤ B := Real.exp_nonneg _
  have hbi : Integrable ρ μ₁ := Integrable.of_bound hρ.aestronglyMeasurable B
    (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using hb x))
  let Y (n : ℤ) (x : ℝ) := ENNReal.ofReal ‖shift (modρ ρ n) 0 1 J x‖
  let Z (n : ℕ) (x : ℝ) := ⨆ i : ℤ, ⨆ (_h : i.natAbs ≤ n), Y i x
  have hYm (n : ℤ) : Measurable (Y n) :=
    (show Measurable (fun x => shift (modρ ρ n) 0 1 J x)
      from measurable_shift_comp (measurable_mod hρ _) measurable_const measurable_const measurable_id J)
      |>.norm.ennreal_ofReal
  have hZm (n : ℕ) : Measurable (Z n) :=
    Measurable.iSup fun i => Measurable.iSup fun (_ : i.natAbs ≤ n) => hYm i
  have hZo : Monotone Z := fun n m h x => iSup_le fun i => iSup_le fun hi =>
    le_iSup₂ (f := fun i (_h : i.natAbs ≤ m) => Y i x) i (le_trans hi h)
  have hZ (x : ℝ) : maxShift ρ 0 1 J x ≤ ⨆ n, Z n x := by
    refine iSup_le fun i =>
      (le_iSup₂ (f := fun l : ℤ => fun (_ : l.natAbs ≤ i.natAbs) => Y l x) i le_rfl).trans
        (le_iSup (fun n => Z n x) i.natAbs)
  refine (lintegral_mono hZ).trans ?_
  rw [lintegral_iSup hZm hZo]
  refine iSup_le fun n => ?_
  let S := ∑ m ∈ Finset.range J, (2:ℝ)^m
  have ht : Tendsto (fun M => S*(B*(n:ℝ)*(2*π))*side M) atTop (𝓝 0) := by
    have hs : Tendsto side atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
    simpa only [mul_zero] using hs.const_mul (S*(B*(n:ℝ)*(2*π)))
  obtain ⟨M,hM,hMJ,hMt⟩ := ((hj J).and
    ((eventually_ge_atTop (J+1)).and (ht.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))))).exists
  change _ < (1:ℝ) at hMt
  obtain ⟨W,hW,hWm,hWe⟩ :=
    hM (liftGrid M ρ) (fun y => (lift_bounds hbi h0 B hb y).1) (by rwa [expU_liftGrid M ρ hbi])
      (fun y => (lift_bounds hbi h0 B hb y).2)
  have Hx (y : Grid M) (x : ℝ) (hx : x ∈ atom y) (hxg : x ∈ G) :
      Z n x ≤ ENNReal.ofReal (W y + 1) := by
    refine iSup_le fun (i : ℤ) => iSup_le fun hi => ?_
    have hw := hWe y (usable_transfer hbi _ (by omega) (hD x hxg) hx) (i:Grid M)
    let f := liftGrid M (modρ ρ (i:ℝ))
    have hh := FinShift_error (B*|(i:ℝ)| * (2*π)*side M) (lift_mod_error M hρ h0 B hb i)
      (show J ≤ M by omega) y
    change ‖FinShift J f y - _‖ ≤ S*_ at hh
    have Hlem : |(i:ℝ)| ≤ (n:ℝ) := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
    have hlim : S*(B*|(i:ℝ)| * (2*π)*side M) ≤ 1 := by
      calc
        _ ≤ S*(B*(n:ℝ)*(2*π)*side M) := by
          have h := side_pos M
          have : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
          gcongr
        _ ≤ 1 := by linarith
    change ENNReal.ofReal _ ≤ _
    apply ENNReal.ofReal_le_ofReal
    have hfi (x : ℝ) : ‖modρ ρ i x‖ ≤ B := by rw [norm_mod h0]; exact hb _
    rw [← lift_shift J hMJ _ (measurable_mod hρ _) B hfi hx]
    have HE := norm_sub_norm_le (FinShift J f y) (FinShift J (finMod (liftGrid M ρ) (i:Grid M)) y)

    change ‖FinShift J f y‖ ≤ W y + 1
    linarith
  let V := G.indicator (Z n)
  have HV : (∫⁻ x in G, Z n x) = ∫⁻ x in unitInt, V x := by
    unfold V
    rw [lintegral_indicator hG, Measure.restrict_restrict hG, inter_eq_left.mpr hGu]
  rw [HV, atom_partition M, lintegral_iUnion atom_measurable atom_disjoint, tsum_fintype]
  have Hv (y : Grid M) :
      (∫⁻ x in atom y, V x) ≤ ENNReal.ofReal ((W y+1)*side M) := by
    calc
      _ ≤ ∫⁻ _ in atom y, ENNReal.ofReal (W y+1) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (atom_measurable y)] with x hx
        by_cases H : x ∈ G
        · simpa [V,H] using Hx y x hx H
        · simp [V,H]
      _ = _ := by rw [setLIntegral_const, atom_volume,
                       ENNReal.ofReal_mul (by linarith [hW y] : 0 ≤ W y+1)]
  refine (Finset.sum_le_sum (fun y _ => Hv y)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · apply ENNReal.ofReal_le_ofReal
    calc
      ∑ y, _ = expU (fun y => W y + 1) := by simp only [expU,smul_eq_mul,← Finset.sum_mul] <;> ring
      _ ≤ C*(2:ℝ)^j+1 := by rw [expU_add_one M W]; linarith
      _ ≤ _ := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)]
  · intro y _; have := side_pos M; have := hW y; positivity

end
end FourierLLogL.Dyadic

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Kappa
attribute [-instance] _root_.OAI.FourierLLogL.Period.origins_fin _root_.OAI.FourierLLogL.Period.scales_fin _root_.OAI.FourierLLogL.Period.window_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The translation-averaged Haar kernel -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

lemma kappa_eq_mean (t : ℝ) : kappa t =
    ∫ v, haarG v * haarH (v-t) ∂μ₁ := by
  apply Eq.symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv; rw [G_outside hv, zero_mul]

private lemma step_split {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) (x) :
    Step a c x = Step a b x + Step b c x := by
  unfold Step
  simp only [indicator_apply, mem_Ico]
  split_ifs <;> grind

private lemma haarH_step (x) :
    haarH x = (P 0 x + P 1 x) - (P 2 x + P 3 x) := by
  change Step 0 (1/2) x - Step (1/2) 1 x = _
  rw [step_split (b:=1/4) (by norm_num) (by norm_num) x,
    step_split (c:=1) (b:=3/4) (by norm_num) (by norm_num) x]
  norm_num [P]

private lemma step_twice (a b c x : ℝ) :
    Step b c (2*x-a) = Step ((b+a)/2) ((c+a)/2) x := by
  simp only [Step, indicator_apply, mem_Ico]
  split_ifs <;> grind

private lemma haarG_step (x) :
    haarG x = (P 0 x - P 1 x) - (P 2 x - P 3 x) := by
  change Step 0 (1/2) (2*x) - Step (1/2) 1 (2*x) -
    (Step 0 (1/2) (2*x-1) - Step (1/2) 1 (2*x-1)) = _
  nth_rw 1 2 [show 2*x = 2*x - 0 from (sub_zero _).symm]
  simp only [step_twice]
  norm_num [P]

private lemma step_trans (a b t x : ℝ) : Step a b (x-t) = Step (a+t) (b+t) x := by
  simp only [Step, indicator_apply, mem_Ico]
  split_ifs <;> grind

private lemma step_mul (a b c d x : ℝ) :
    Step a b x * Step c d x = Step (max a c) (min b d) x := by
  simp only [Step, indicator_apply, mem_Ico, max_le_iff, lt_min_iff]
  split_ifs <;> grind

private lemma integrable_step (a b) : Integrable (Step a b) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ico
  exact integrable_const _

private lemma integral_step (a b) : (∫ v, Step a b v) = max 0 (b-a) := by
  unfold Step
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal']
  rw [max_comm]

private lemma pair_id (t x : ℝ) (n m) : P n x * P m (x-t) =
    Step (max ((n:ℝ)/4) ((m:ℝ)/4+t)) (min ((n:ℝ)/4+1/4) ((m:ℝ)/4+1/4+t)) x := by
  unfold P; rw [step_trans, step_mul]

private lemma integrable_pair (t : ℝ) (n m) : Integrable (fun x => P n x * P m (x-t)) := by
  simp_rw [pair_id]
  exact integrable_step _ _

private lemma integral_pair (t : ℝ) (n m) : (∫ x, P n x * P m (x-t)) =
    hatK (t-(((n:ℝ)-m)/4)) := by
  simp_rw [pair_id]
  rw [integral_step, hatK]
  congr 1
  rw [abs_eq_max_neg]
  grind

lemma kappa_eq (t : ℝ) :
    kappa t = hatK (t-3/4) - hatK (t+3/4) + 3*hatK (t+1/4) - 3*hatK (t-1/4) := by
  let F (n : ℕ) (x : ℝ) := P n x * haarH (x-t)
  let G (n : ℕ) :=
    (∫ x, P n x * P 0 (x-t)) + (∫ x, P n x * P 1 (x-t)) -
    ((∫ x, P n x * P 2 (x-t)) + (∫ x, P n x * P 3 (x-t)))
  have H (n : ℕ) : Integrable (F n) ∧ (∫ x, F n x) = G n := by
    let f (m : ℕ) (x : ℝ) := P n x * P m (x-t)
    have hm (m) : Integrable (f m) := integrable_pair t n m
    have he (x : ℝ) : F n x = (f 0 x + f 1 x)-(f 2 x + f 3 x) := by
      unfold F f; rw [haarH_step]; ring
    have hfunc : F n = fun x => (f 0 x + f 1 x)-(f 2 x + f 3 x) := funext he
    have h1 : Integrable fun x => f 0 x + f 1 x := (hm _).add (hm _)
    have h2 : Integrable fun x => f 2 x + f 3 x := (hm _).add (hm _)
    rw [hfunc, integral_sub h1 h2, integral_add (hm 0) (hm 1), integral_add (hm 2) (hm 3)]
    exact ⟨h1.sub h2, rfl⟩
  have he (x) : haarG x * haarH (x-t) = (F 0 x - F 1 x)-(F 2 x - F 3 x) := by
    rw [haarG_step]; unfold F; ring
  unfold kappa
  simp_rw [he]
  have h1 : Integrable (fun x => F 0 x - F 1 x) := (H _).1.sub (H _).1
  have h2 : Integrable (fun x => F 2 x - F 3 x) := (H _).1.sub (H _).1
  rw [integral_sub h1 h2, integral_sub (H 0).1 (H 1).1, integral_sub (H 2).1 (H 3).1]
  simp_rw [(H _).2]
  dsimp only [G]
  simp_rw [integral_pair]
  push_cast
  ring_nf

lemma hatK_cont : Continuous hatK := by unfold hatK; fun_prop
lemma hatK_neg (x) : hatK (-x) = hatK x := by simp [hatK]
lemma hatK_bound (x) : |hatK x| ≤ 1/4 := by unfold hatK; grind
lemma hatK_zero {x : ℝ} (hx : (1/4:ℝ) ≤ |x|) : hatK x = 0 := max_eq_left (by linarith)

lemma kappa_cont : Continuous kappa := by
  have heq := funext kappa_eq
  rw [heq]
  have hh := hatK_cont
  fun_prop

lemma kappa_neg (t) : kappa (-t) = - kappa t := by
  rw [kappa_eq, kappa_eq]
  simp only [show ∀ a : ℝ, -t+a = -(t-a) by intro a; ring,
    show ∀ a : ℝ, -t-a = -(t+a) by intro a; ring, hatK_neg]
  ring

lemma kappa_outside (t : ℝ) (ht : 1 ≤ |t|) : kappa t = 0 := by
  rw [kappa_eq]
  rw [hatK_zero (by grind), hatK_zero (by grind), hatK_zero (by grind), hatK_zero (by grind)]
  norm_num

lemma kappa_bound (t : ℝ) : |kappa t| ≤ 2 := by
  rw [kappa_eq]
  have a := hatK_bound (t-3/4)
  have b := hatK_bound (t+3/4)
  have c := hatK_bound (t+1/4)
  have d := hatK_bound (t-1/4)
  grind


lemma hatK_integral (a : ℝ) : (∫ t in Ico (a-1/4) (a+1/4), hatK (t-a)) = 1/16 := by
  have hc : Continuous fun t => hatK (t-a) := hatK_cont.comp (continuous_id.sub continuous_const)
  rw [seg_eq_interval _ (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (a-1/4) a)
      (hc.intervalIntegrable a (a+1/4))]
  have hL : (∫ t in a-1/4..a, hatK (t-a)) = ∫ t in a-1/4..a, (t+(1/4-a)) := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    unfold hatK
    grind
  have hR : (∫ t in a..a+1/4, hatK (t-a)) = ∫ t in a..a+1/4, ((1/4+a)-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    unfold hatK
    grind
  rw [hL,hR, intervalIntegral.integral_add, intervalIntegral.integral_sub (a:=a)]
  · norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma hatK_inside {a : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 3/4) :
    (∫ t in Ico (0:ℝ) 1, hatK (t-a)) = 1/16 := by
  have hh (t) (ht : t ∉ Ico (a-1/4) (a+1/4)) : hatK (t-a) = 0 :=
    hatK_zero (by grind)
  rw [← hatK_integral a, setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hh]
  intro t ht; apply hh; grind

lemma hatK_outside {a : ℝ} (ha : 1/4 ≤ a) :
    (∫ t in Ico (0:ℝ) 1, hatK (t+a)) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero ?_
  intro t ht
  exact hatK_zero (by grind)

lemma kappa_integral : (∫ t in Ico (0:ℝ) 1, kappa t) = constK := by
  simp_rw [kappa_eq]
  have hL (a : ℝ) : IntegrableOn (fun t => hatK (t-a)) (Ico (0:ℝ) 1) := by
    refine seg_integrable _ (hatK_cont.measurable.comp (by fun_prop)) (1/4) _ _ ?_
    intro t _; exact hatK_bound _
  have hR (a : ℝ) : IntegrableOn (fun t => hatK (t+a)) (Ico (0:ℝ) 1) := by
    simpa using hL (-a)
  rw [integral_sub, integral_add, integral_sub]
  · rw [integral_const_mul, integral_const_mul, hatK_inside (by norm_num) (by norm_num),
      hatK_inside (by norm_num) (by norm_num), hatK_outside (by norm_num),
      hatK_outside (by norm_num)]; norm_num [constK]
  all_goals first
    | exact hR _
    | exact hL _
    | exact (hL _).sub (hR _)
    | exact Integrable.const_mul (hR _) _
    | exact Integrable.const_mul (hL _) _
    | exact ((hL _).sub (hR _)).add (Integrable.const_mul (hR _) _)

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Kernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Hilbert kernel comparison -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

lemma kernel_measurable (δ) : Measurable (kernel δ) := by
  refine StronglyMeasurable.measurable ?_
  unfold kernel
  refine StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_)
  exact (kappa_cont.measurable.comp
    (measurable_fst.div measurable_snd)).div (measurable_snd.pow_const 2)

lemma kernel_neg (δ t : ℝ) : kernel δ (-t) = - kernel δ t := by
  unfold kernel
  simp_rw [neg_div, kappa_neg, neg_div, integral_neg]

private lemma recip_deriv (t x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun r : ℝ => t/r) (-t/x^2) x := by
  have h := (hasDerivAt_const x t).div (hasDerivAt_id' x) hx
  simp only [zero_mul, mul_one, zero_sub] at h
  exact h

private lemma recip_cont {δ : ℝ} (hd : 0 < δ) (hb : δ ≤ 1) (t : ℝ) :
    ContinuousOn (fun r : ℝ => -t / r^2) (uIcc δ 1) := by
  rw [uIcc_of_le hb]
  exact continuousOn_const.div (continuousOn_id.pow 2)
    (fun x hx => pow_ne_zero _ (hd.trans_le hx.1).ne')

lemma kernel_small {δ : ℝ} (hd : 0 < δ) (hb : δ ≤ 1) (t : ℝ) :
    |kernel δ t| ≤ 2 / δ := by
  have nn (x : ℝ) (hx : x ∈ uIcc δ 1) : x ≠ 0 :=
    (hd.trans_le ((show x ∈ Icc δ 1 by rwa [uIcc_of_le hb] at hx).1)).ne'
  have hc : ContinuousOn (fun r : ℝ => kappa (t/r) / r^2) (uIcc δ 1) :=
    (kappa_cont.comp_continuousOn (continuousOn_const.div continuousOn_id nn)).div
      (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (nn x hx))
  have hI :
      ∀ c : ℝ, (∫ r in δ..1, -c / r^2) = c/1 - c/δ := fun c =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => recip_deriv c x (nn x hx))
      (recip_cont hd hb c).intervalIntegrable
  unfold kernel
  rw [seg_eq_interval _ hb, abs_le]
  constructor
  · apply le_trans (b := ∫ r in δ..1, -(2:ℝ) / r^2) ?_
      (intervalIntegral.integral_mono_on hb (recip_cont hd hb _).intervalIntegrable
        hc.intervalIntegrable (fun x _ => div_le_div_of_nonneg_right
          (abs_le.mp (kappa_bound _)).1 (sq_nonneg x)))
    rw [hI]; linarith
  · have h := intervalIntegral.integral_mono_on (μ:=volume) hb hc.intervalIntegrable
      (recip_cont hd hb (-2)).intervalIntegrable (fun x _ => by
        exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (kappa_bound (t/x))).2]) (sq_nonneg x))
    refine h.trans ?_
    rw [hI]
    simp
    ring_nf
    norm_num

lemma kernel_middle_id {t δ : ℝ} (hd : 0 < δ) (ht : δ ≤ t) (hb : t ≤ 1) :
    t * kernel δ t = constK - ∫ x in (0:ℝ)..t, kappa x := by
  have hb' := ht.trans hb
  have heq := intervalIntegral.integral_comp_mul_deriv (a:=δ) (b:=1) (fun x hx =>
    recip_deriv t x ((hd.trans_le
      ((show x ∈ Icc δ 1 by rwa [uIcc_of_le hb'] at hx).1)).ne'))
    (recip_cont hd hb' t) kappa_cont
  simp only [Function.comp_apply, div_one] at heq
  have H1 : (-t)* kernel δ t = ∫ x in t/δ..t, kappa x := by
    rw [← heq, kernel, seg_eq_interval _ hb', ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change -t * (_ / x^2) = _ * (-t / x^2)
    ring
  have hI : (∫ x in 1..t/δ, kappa x) = 0 := by
    have hg : (1:ℝ) ≤ t / δ := (le_div_iff₀ hd).mpr (by simpa)
    rw [← seg_eq_interval kappa hg]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      kappa_outside x (hx.1.trans (le_abs_self _))
  have hK := kappa_integral
  rw [seg_eq_interval _ (by norm_num)] at hK
  rw [intervalIntegral.integral_symm] at H1
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (kappa_cont.intervalIntegrable 0 t (μ:=volume)) (kappa_cont.intervalIntegrable t 1)
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (kappa_cont.intervalIntegrable t 1 (μ:=volume)) (kappa_cont.intervalIntegrable 1 (t/δ))
  linarith

lemma kernel_middle_pos {t δ : ℝ} (hd : 0 < δ) (ht : δ ≤ t) (hb : t ≤ 1) :
    |kernel δ t - constK / t| ≤ 2 := by
  have hp := hd.trans_le ht
  have hid := kernel_middle_id hd ht hb
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t) (fun x _ => show ‖kappa x‖ ≤ 2 from kappa_bound x)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hp, abs_le] at hh
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    field_simp
    nlinarith [hh.2]
  · rw [sub_le_iff_le_add]
    field_simp
    nlinarith [hh.1]

lemma kernel_middle {t δ : ℝ} (hd : 0 < δ) (ht : δ ≤ |t|) (hb : |t| ≤ 1) :
    |kernel δ t - constK / t| ≤ 2 := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht hb; exact kernel_middle_pos hd ht hb
  · rw [abs_of_nonpos h] at ht hb
    have H := kernel_middle_pos hd ht hb
    rw [kernel_neg, div_neg, show -kernel δ t - -(constK / t) = -(kernel δ t - constK / t) by ring, abs_neg] at H
    exact H

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Translate
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal _root_.OAI.FourierLLogL.Period.origins_fin _root_.OAI.FourierLLogL.Period.scales_fin _root_.OAI.FourierLLogL.Period.window_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Translation averaging -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

private lemma flip_dilate (g : ℝ → ℂ) (d c : ℝ) (hc : 0 < c) :
    (∫ x : ℝ, g (d-c*x)) = c⁻¹ • ∫ x : ℝ, g x := by
  have h := Measure.integral_comp_mul_left (fun x => g (d+x)) (-c)
  simp_rw [neg_mul, ← sub_eq_add_neg] at h
  rw [integral_add_left_eq_self] at h
  simpa [abs_of_pos (inv_pos.mpr hc)] using h

/-- Translation average over origins for a single length. -/
lemma jump_average_all (F : ℝ → ℂ) (hf : Measurable F) (B : ℝ) (hb : ∀ x, ‖F x‖ ≤ B)
    (x r b : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    (∫ a : ℝ, jump F (a+b) r x) =
      ∫ t in window, kappa (t/r) • F (x-t) := by
  let J (a : ℝ) := jump F (a+b) r x
  let f (v : ℝ) := haarG v • ∫ w, haarH w • F (x-r*(v-w)) ∂μ₁
  have heq (v : ℝ) : J (x-b-r*v) = f v := by
    have H : (x - (x-b-r*v+b))/r = v := by field_simp <;> ring
    unfold J f jump coeffH
    rw [H]
    simp_rw [show ∀ w, x-b-r*v+b+r*w = x-r*(v-w) by intro w; ring]
  have hA : (∫ a : ℝ, J a) = r • ∫ v, f v ∂μ₁ := by
    have HH := flip_dilate J (x-b) r hr
    simp_rw [heq] at HH
    have Hsupport : (∫ v, f v ∂μ₁) = ∫ v : ℝ, f v := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun v hv => by unfold f; rw [G_outside hv, zero_smul])
    rw [Hsupport, HH, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let W (v t : ℝ) := haarG v • (haarH (v-t) • F (x-r*t))
  have hw (v : ℝ) (hv : v ∈ unitInt) :
      f v = ∫ t in window, W v t := by
    have HH := flip_dilate (fun w => haarH w • F (x-r*(v-w))) v 1 (by norm_num)
    simp only [one_mul, sub_sub_cancel, inv_one, one_smul] at HH
    have Hs : (∫ w, haarH w • F (x-r*(v-w)) ∂μ₁) =
        ∫ w, haarH w • F (x-r*(v-w)) := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun w hw => by rw [H_outside hw, zero_smul])
    have Hs' : (∫ t in window, haarH (v-t) • F (x-r*t)) =
        ∫ t, haarH (v-t) • F (x-r*t) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [H_outside, zero_smul]
      rintro ⟨h1,h2⟩
      exact ht ⟨by linarith [hv.1], by linarith [hv.2]⟩
    change haarG v • _ = ∫ t in window, haarG v • (haarH (v-t) • F (x-r*t))
    rw [integral_smul, Hs, Hs', HH]
  have hWm : Measurable (uncurry W) :=
    (measurableG.comp measurable_fst).smul
      ((measurableH.comp (measurable_fst.sub measurable_snd)).smul
        (hf.comp (measurable_const.sub (measurable_const.mul measurable_snd))))
  have : IsFiniteMeasure (volume.restrict window) :=
    show IsFiniteMeasure (volume.restrict (Ico (-1:ℝ) 1)) from inferInstance
  have hWi : Integrable (uncurry W) (μ₁.prod (volume.restrict window)) := by
    apply Integrable.of_bound hWm.aestronglyMeasurable B
    refine ae_of_all _ fun ⟨v,t⟩ => ?_
    simp only [W, uncurry_apply_pair, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (G_bound _)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (H_bound _)).trans (hb _)
  have hK (t : ℝ) : (∫ v, W v t ∂μ₁) = kappa t • F (x-r*t) := by
    dsimp only [W]; simp_rw [smul_smul]
    rw [integral_smul_const, kappa_eq_mean]
  have hB : (∫ v, f v ∂μ₁) = ∫ t in window, kappa t • F (x-r*t) := by
    rw [show (∫ v, f v ∂μ₁) = ∫ v, (∫ t in window, W v t) ∂μ₁ from
      setIntegral_congr_fun measurable_unitInt hw, integral_integral_swap hWi]
    simp_rw [hK]
  let q (t : ℝ) := kappa (t/r) • F (x-t)
  have Q : ∀ t, q (r*t) = kappa t • F (x-r*t) := fun t => by
    unfold q; rw [mul_div_cancel_left₀ t hr.ne']
  have hg : ∀ t ∉ window, 1 ≤ |t| := by
    unfold window; grind
  have hq : (∫ t in window, q t) = ∫ t, q t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    unfold q
    rw [kappa_outside, zero_smul]
    rw [abs_div, abs_of_pos hr]
    exact (le_div_iff₀ hr).mpr (by linarith [hg t ht])
  have hq' : (∫ t in window, q (r*t)) = ∫ t, q (r*t) := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by rw [Q, kappa_outside t (hg t ht), zero_smul])
  have htrans : (∫ t in window, kappa t • F (x-r*t)) = r⁻¹ • ∫ t in window, q t := by
    simp_rw [← Q]
    rw [hq, hq', Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hr)]
  change (∫ a : ℝ, J a) = ∫ t in window, q t
  rw [hA, hB, htrans, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

lemma jump_average (F : ℝ → ℂ) (hf : Measurable F) (B : ℝ) (hb : ∀ x, ‖F x‖ ≤ B)
    {x s : ℝ} (n k : ℕ) (hk : k < 2^n) (hx : x ∈ unitInt) (hs : 0 < s) (hs' : s ≤ 1) :
    (∫ a in origins, jump F (lft a s n k) (s*side n) x) =
      ∫ t in window, kappa (t/(s*side n)) • F (x-t) := by
  have hr : 0 < s*side n := mul_pos hs (side_pos _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact jump_average_all F hf B hb x _ _ hr
      ((mul_le_mul_of_nonneg_right hs' (side_pos n).le).trans
        (by simpa using side_le n))
  · intro a ha
    apply jump_outside hr
    intro ht
    obtain ⟨h1,h2⟩ := cell_in_top a hs hk ht
    exact ha ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma haarLayer_average (F : ℝ → ℂ) (hf : Measurable F) (B : ℝ) (hb : ∀ x, ‖F x‖ ≤ B)
    {x s : ℝ} (n : ℕ) (hx : x ∈ unitInt) (hs : 0 < s) (hs' : s ≤ 1) :
    (∫ a in origins, haarLayer F a s n x) =
      (2:ℝ)^n • ∫ t in window, kappa (t/(s*side n)) • F (x-t) := by
  unfold haarLayer
  rw [integral_finsetSum]
  · calc
      _ = ∑ _ ∈ Finset.range (2^n), ∫ t in window, kappa (t/(s*side n)) • F (x-t) :=
        Finset.sum_congr rfl fun k hk => jump_average F hf B hb n k (Finset.mem_range.mp hk) hx hs hs'
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
                  norm_cast
  · intro k hk
    refine seg_integrable _ (measurable_jump_comp hf ?_ measurable_const measurable_const) B _ _
      (fun a _ => bounded_jump hf B hb _ _ _)
    exact measurable_id.add_const _

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Scale
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

lemma seg_integral_slices (a b : ℝ) (h : ℝ → ℝ → ℂ) (A : Set ℝ)
    (hm : Measurable (uncurry h)) (B : ℝ)
    (hb : ∀ s ∈ Ico a b, ∀ y, ‖h s y‖ ≤ B) [IsFiniteMeasure (volume.restrict A)] :
    IntegrableOn (fun s => ∫ y in A, h s y) (Ico a b) := by
  refine seg_integrable _ hm.stronglyMeasurable.integral_prod_right.measurable
    (∫ _ in A, B) _ _ (fun s hs => ?_)
  apply (norm_integral_le_integral_norm _).trans
  have hm' : Measurable (h s) := hm.comp (measurable_const.prodMk measurable_id)
  exact integral_mono (Integrable.of_bound hm'.aestronglyMeasurable B
    (ae_of_all _ (hb _ hs))).norm (integrable_const _) (hb _ hs)

lemma measurable_layer {X : Type*} [MeasurableSpace X] {F : ℝ → ℂ} (hf : Measurable F)
    {A R O : X → ℝ} (hA : Measurable A) (hR : Measurable R) (hO : Measurable O) (n) :
    Measurable fun y => haarLayer F (A y) (R y) n (O y) :=
  Finset.measurable_sum _ fun _ _ =>
    measurable_jump_comp hf (hA.add (measurable_const.mul (hR.mul measurable_const)))
      (hR.mul measurable_const) hO

private lemma inv_sq_bound {s : ℝ} (hs : s ∈ scales) : ‖(1/s^2:ℝ)‖ ≤ 4 := by
  have hh := hs.1
  have h1 : 0 < s := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma weight_bound {c : ℝ} {v : ℂ} (hc : c ∈ scales) {B : ℝ}
    (h : ‖v‖ ≤ B) : ‖(1/c^2) • v‖ ≤ 4 * B := by
  rw [norm_smul]
  apply mul_le_mul (inv_sq_bound hc) h (norm_nonneg _)
  norm_num

private lemma average_succ (F : ℝ → ℂ) (hf : Measurable F) (B : ℝ) (hb : ∀ y, ‖F y‖ ≤ B)
    (x : ℝ) (J : ℕ) :
    averageH F x (J+1) = averageH F x J +
      ∫ s in scales, (1/s^2) • ∫ a in origins, haarLayer F a s J x := by
  let U (s a : ℝ) := shift F a s J x
  let V (s a : ℝ) := haarLayer F a s J x
  have hu : Measurable (uncurry U) :=
    measurable_shift_comp hf measurable_snd measurable_fst measurable_const J
  have hv : Measurable (uncurry V) :=
    measurable_layer hf measurable_snd measurable_fst measurable_const J
  have hUb (s a) := bounded_shift hf B hb a s J x
  let C := ∑ n ∈ Finset.range J, (2:ℝ)^n*B
  have HI (w : ℝ → ℝ → ℂ) (hw : Measurable (uncurry w)) (C : ℝ)
      (hW : ∀ s a, ‖w s a‖ ≤ C) :
      (∀ s, IntegrableOn (w s) origins) ∧
      IntegrableOn (fun s => (1/s^2) • ∫ a in origins, w s a) scales := by
    refine ⟨fun s => Integrable.of_bound (hw.of_uncurry_left.aestronglyMeasurable)
      C (ae_of_all _ (hW s)), ?_⟩
    simp_rw [← integral_smul]
    apply seg_integral_slices _ _ _ _ (_ : Measurable _) (4*C) (fun s hs a => weight_bound hs (hW s a))
    exact (measurable_const.div (measurable_fst.pow_const 2)).smul hw
  obtain ⟨hUI,hUI'⟩ := HI U hu C hUb
  obtain ⟨hVI,hVI'⟩ := HI V hv ((2:ℝ)^J * B) (fun s a => bounded_haarLayer hf B hb a s J x)
  have heq (s : ℝ) :
      (1/s^2) • (∫ a in origins, shift F a s (J+1) x) =
        ((1/s^2) • ∫ a in origins, U s a) + ((1/s^2) • ∫ a in origins, V s a) := by
    simp_rw [show ∀ a, shift F a s (J+1) x = U s a + V s a by
      intro a; exact Finset.sum_range_succ (fun n => haarLayer F a s n x) J]
    rw [integral_add (hUI s) (hVI s), smul_add]
  unfold averageH
  simp_rw [heq, integral_add hUI' hVI']
  rfl

private lemma scale_subst (n : ℕ) (t : ℝ) :
    (∫ s in scales, (1/s^2)*((2:ℝ)^n)*kappa (t/(s*side n))) =
      portion (side (n+1)) (side n) t := by
  let f (r : ℝ) := kappa (t/r)/r^2
  have hp := side_pos n
  have hh := seg_translate_scale f 0 (by norm_num : (1/2:ℝ) ≤ 1) hp
  simp only [zero_add, mul_one] at hh
  have H (s : ℝ) : (1/s^2)*((2:ℝ)^n)*kappa (t/(s*side n)) =
      side n • f (side n * s) := by
    rw [show (2:ℝ)^n = (side n)⁻¹ by
      field_simp
      exact pow_mul_side _]
    unfold f
    rw [mul_comm (side n) s, smul_eq_mul, mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp

  unfold scales portion
  simp_rw [H]
  rw [integral_smul, hh, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, side_succ]
  simp only [f, div_eq_mul_inv, one_mul]

private lemma kernel_split (J : ℕ) (t : ℝ) :
    kernel (side (J+1)) t = kernel (side J) t + portion (side (J+1)) (side J) t := by
  let f (r : ℝ) := kappa (t/r)/r^2
  have hJ := side_pos J
  have hlt : side (J+1) ≤ side J := by rw [side_succ]; linarith
  have hi {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    have H (x : ℝ) (hx : x ∈ Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
    exact (kappa_cont.comp_continuousOn (continuousOn_const.div continuousOn_id H)).div
      (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (H x hx))
  rw [kernel, kernel, portion, seg_eq_interval f (side_le (J+1)), seg_eq_interval f (side_le J),
    seg_eq_interval f hlt, add_comm (a:=(∫ x in side J..1, f x)), intervalIntegral.integral_add_adjacent_intervals
      (hi (side_pos _) hlt) (hi (side_pos _) (side_le J))]

lemma convolution_average (F : ℝ → ℂ) (hf : Measurable F) (B : ℝ) (hb : ∀ y, ‖F y‖ ≤ B)
    {x : ℝ} (hx : x ∈ unitInt) (J) :
    averageH F x J = convK F x J := by
  induction J with
  | zero =>
    simp [averageH, convK, shift, kernel, side]
  | succ n ih =>
    let q (t : ℝ) := F (x-t)
    have hq : Measurable q := hf.comp (by fun_prop)
    let r := side n
    let V (s t : ℝ) := (1/s^2*(2:ℝ)^n*kappa (t/(s*r))) • q t
    have heq : (∫ s in scales, (1/s^2) • ∫ a in origins, haarLayer F a s n x) =
        ∫ t in window, portion (side (n+1)) r t • q t := by
      have Hs (s : ℝ) (hs : s ∈ scales) :
          ((1/s^2) • ∫ a in origins, haarLayer F a s n x) = ∫ t in window, V s t := by
        have hs' : 0 < s := by linarith [hs.1]
        rw [haarLayer_average F hf B hb n hx hs' hs.2.le, smul_smul, ← integral_smul]
        unfold V q r
        simp_rw [smul_smul]
      have HVm : Measurable (uncurry V) :=
        (((measurable_const.div (measurable_fst.pow_const 2)).mul measurable_const).mul
          (kappa_cont.measurable.comp (measurable_snd.div (measurable_fst.mul measurable_const)))).smul
          (hq.comp measurable_snd)
      have Hi : Integrable (uncurry V) ((volume.restrict scales).prod (volume.restrict window)) := by
        apply Integrable.of_bound HVm.aestronglyMeasurable ((4*(2:ℝ)^n*2)*B)
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)]
          with ⟨s,t⟩ ⟨hs,_⟩
        dsimp only [uncurry_apply_pair, V, q]
        rw [norm_smul, norm_mul, norm_mul, Real.norm_eq_abs (kappa _)]
        have h := inv_sq_bound hs
        gcongr
        all_goals first | simp | exact kappa_bound _ | exact hb _
      calc
        _ = ∫ s in scales, ∫ t in window, V s t := setIntegral_congr_fun measurableSet_Ico Hs
        _ = ∫ t in window, ∫ s in scales, V s t := integral_integral_swap Hi
        _ = _ := by
          dsimp only [V, r]
          simp_rw [integral_smul_const, scale_subst]
    have Hk (n : ℕ) : IntegrableOn (fun t => kernel (side n) t • F (x-t)) window := by
      apply seg_integrable _ ((kernel_measurable _).smul hq)
        ((2/(side n)) * B)
      intro t _
      change ‖kernel (side n) t • F (x-t)‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul (kernel_small (side_pos _) (side_le _) t) (hb _) (norm_nonneg _)
        (div_nonneg (by norm_num) (side_pos _).le)
    let V' (t : ℝ) := portion (side (n+1)) r t • F (x-t)
    have H (t : ℝ) : kernel (side (n+1)) t • F (x-t) =
        kernel (side n) t • F (x-t) + V' t := by rw [kernel_split, add_smul]
    have Hi : IntegrableOn V' window := by
      rw [show V' = (fun t => kernel (side (n+1)) t • F (x-t)) -
        (fun t => kernel (side n) t • F (x-t)) by ext t; simp [H]]
      exact (Hk _).sub (Hk _)
    rw [average_succ F hf B hb, ih, heq, convK, convK]
    simp_rw [H, integral_add (Hk n) Hi]
    rfl


lemma measurable_maxConvK {ρ : ℝ → ℝ} (hρ : Measurable ρ) (J : ℕ) :
    Measurable (maxConvK ρ J) := by
  refine Measurable.iSup fun n => Measurable.ennreal_ofReal
    (Measurable.norm (show Measurable (fun x => convK (modρ ρ n) x J) from ?_))
  unfold convK
  apply StronglyMeasurable.measurable
  exact StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable
    (((kernel_measurable _).comp measurable_snd).smul
      ((measurable_mod hρ _).comp (measurable_fst.sub measurable_snd))))

lemma convolution_cost {ρ : ℝ → ℝ} (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (B : ℝ) (hb : ∀ y, ρ y ≤ B) (G : Set ℝ) (hG : MeasurableSet G)
    (hGu : G ⊆ unitInt) (Q : ℝ≥0∞) (J : ℕ)
    (H : ∀ s ∈ scales, ∀ a ∈ origins, (∫⁻ x in G, maxShift ρ a s J x) ≤ Q) :
    (∫⁻ x in G, maxConvK ρ J x) ≤ 16 * Q := by
  let Z (x s a : ℝ) := ENNReal.ofReal ‖(1/s^2:ℝ)‖ * maxShift ρ a s J x
  have Hi (x : ℝ) (hx : x ∈ G) :
      maxConvK ρ J x ≤ ∫⁻ s in scales, (∫⁻ a in origins, Z x s a) := by
    refine iSup_le fun n => ?_
    let f := modρ ρ (n:ℝ)
    have hm : Measurable f := measurable_mod hρ _
    have hb' (y : ℝ) : ‖f y‖ ≤ B := by rw [show f y = _ from rfl, norm_mod h0]; exact hb _
    rw [← convolution_average (modρ ρ n) hm B hb' (hGu hx) J]
    unfold averageH
    simp_rw [← integral_smul]
    rw [ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_mono fun s => (enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_mono fun a => ?_
    unfold Z maxShift
    rw [← ofReal_norm, norm_smul, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (le_iSup (fun u : ℤ =>
      ENNReal.ofReal ‖shift (modρ ρ u) a s J x‖) n) _
  have Hm {X : Type} [MeasurableSpace X] (x s a : X → ℝ)
      (hx : Measurable x) (hs : Measurable s) (ha : Measurable a) :
      Measurable fun y => Z (x y) (s y) (a y) :=
    ((measurable_const.div (hs.pow_const 2)).norm.ennreal_ofReal).mul
      (measurable_maxShift_comp hρ ha hs hx _)
  have Hm' : Measurable fun w : ℝ × ℝ => ∫⁻ a in origins, Z w.1 w.2 a := by
    refine Measurable.lintegral_prod_right ?_
    exact Hm _ _ _ (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      measurable_snd
  have HI (s : ℝ) (hs : s ∈ scales) :
      (∫⁻ x in G, (∫⁻ a in origins, Z x s a)) ≤ 16 * Q := by
    have hZ : Measurable (fun p : ℝ × ℝ => Z p.1 s p.2) :=
      Hm _ _ _ measurable_fst measurable_const measurable_snd
    rw [lintegral_lintegral_swap hZ.aemeasurable]
    have hA (a : ℝ) (ha : a ∈ origins) :
        (∫⁻ x in G, Z x s a) ≤ 4 * Q := by
      unfold Z
      rw [lintegral_const_mul _ (show Measurable (maxShift ρ a s J) from
        measurable_maxShift_comp hρ measurable_const measurable_const measurable_id J)]
      exact mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal (inv_sq_bound hs)) (H s hs a ha)
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono hA)).trans ?_
    have HV : volume origins = 4 := by norm_num [origins]
    simp only [setLIntegral_const]
    change 4*Q*volume origins ≤ _
    rw [HV]

    exact le_of_eq (by ring)
  refine (lintegral_mono_ae ((ae_restrict_mem hG).mono Hi)).trans ?_
  rw [lintegral_lintegral_swap Hm'.aemeasurable]
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono HI)).trans ?_
  simp only [setLIntegral_const]
  exact mul_le_of_le_one_right zero_le (by norm_num [scales])

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Dirichlet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Comparing the Fourier projections to the averaged Haar kernel -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

lemma phase_trig (u t : ℝ) :
    phase u t = ↑(Real.cos (ang u t)) + ↑(Real.sin (ang u t)) * Complex.I := by
  unfold phase ang
  rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma phase_sub (u x y : ℝ) :
    phase u (x-y) = phase u x * phase (-u) y := by
  rw [sub_eq_add_neg, phase_add]
  unfold phase
  simp

lemma dirichlet_cont (N : ℕ) : Continuous (dirichlet N) := by
  apply continuous_finsetSum
  exact fun _ _ => phase_cont _

lemma dirichlet_bound (N : ℕ) (t : ℝ) :
    ‖dirichlet N t‖ ≤ 2*(N:ℝ)+1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_unimod, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  exact_mod_cast (by omega : ((N:ℤ)+1-(-(N:ℤ))).toNat ≤ 2*N+1)

lemma dirichlet_succ (N : ℕ) (t : ℝ) :
    dirichlet (N+1) t = dirichlet N t + ↑(2 * Real.cos (ang (N+1:ℕ) t)) := by
  unfold dirichlet
  let M : ℤ := N
  have heq : Finset.Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) =
      insert (M+1) (insert (-M-1) (Finset.Icc (-M) M)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    dsimp [M]; omega
  have h1 : M+1 ∉ insert (-M-1) (Finset.Icc (-M) M) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    dsimp [M]; omega
  have h2 : -M-1 ∉ Finset.Icc (-M) M := by
    simp only [Finset.mem_Icc]; omega
  rw [heq, Finset.sum_insert h1, Finset.sum_insert h2]
  have h3 : ang ((↑(-M-1) : ℝ)) t = -ang (N+1:ℕ) t := by unfold M ang; push_cast <;> ring
  have h4 : ((↑(M+1):ℝ)) = ((N+1:ℕ):ℝ) := by simp [M]
  rw [phase_trig, phase_trig, h3, h4, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  dsimp only [M]
  ring

lemma dirichlet_sin (N : ℕ) (t : ℝ) :
    dirichlet N t * ↑(Real.sin (π*t)) = ↑(Real.sin (ang N t + π*t)) := by
  induction N with
  | zero => simp [dirichlet, phase, ang]
  | succ n ih =>
    rw [dirichlet_succ, add_mul, ih, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have H : ang n t + π*t = ang (n+1:ℕ) t - π*t := by
      unfold ang; push_cast <;> ring
    rw [H, Real.sin_sub, Real.sin_add]
    ring

lemma sin_posabs {q : ℝ} (hq : |q| ≤ π/2) :
    |q|/2 ≤ |Real.sin q| := by
  have H := Real.mul_abs_le_abs_sin hq
  apply le_trans _ H
  have hc : 1/2 ≤ 2 / (π:ℝ) := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  nlinarith [abs_nonneg q]

lemma dirichlet_id (N : ℕ) {t : ℝ} (ht : t ∈ centerWin) (hn : t ≠ 0) :
    dirichlet N t = ↑(Real.cos (ang N t) +
      Real.sin (ang N t) * (Real.cos (π*t) / Real.sin (π*t))) := by
  have hh : |π*t| ≤ π/2 := by
    rcases ht with ⟨h1,h2⟩
    rw [abs_le]; constructor <;> nlinarith [Real.pi_pos]
  have hsin : Real.sin (π*t) ≠ 0 := by
    have H1 := abs_pos.mpr (mul_ne_zero Real.pi_pos.ne' hn)
    have H2 := sin_posabs hh
    intro h
    rw [h,abs_zero] at H2
    linarith
  have H := dirichlet_sin N t
  apply mul_right_cancel₀ (by exact_mod_cast hsin : (↑(Real.sin (π*t)) : ℂ) ≠ 0)
  rw [H, ← Complex.ofReal_mul, Real.sin_add]; congr 1; field_simp <;> ring

lemma cot_error {q : ℝ} (hq : |q| ≤ π/2) (hn : q ≠ 0) :
    |Real.cos q / Real.sin q - 1/q| ≤ 4 := by
  have hk := sin_posabs hq
  have hp : 0 < |q| := abs_pos.mpr hn
  have hs' : 0 < |Real.sin q| := by linarith
  have hs : Real.sin q ≠ 0 := abs_pos.mp hs'
  have h2 : |q| ≤ 2 := by linarith [Real.pi_lt_four]
  have hcos : |Real.cos q - 1| ≤ |q|^2 / 2 := by
    rw [abs_le, sq_abs]
    constructor
    · linarith [@Real.one_sub_sq_div_two_le_cos q]
    · nlinarith [Real.cos_le_one q]
  have H : |q * Real.cos q - Real.sin q| ≤ |q|^3 := by
    rw [show q * Real.cos q - Real.sin q = q * (Real.cos q - 1) + (q-Real.sin q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    calc
      _ ≤ |q| * (|q|^2/2) + |q|^3/6 := add_le_add
        (mul_le_mul_of_nonneg_left hcos hp.le) (Real.abs_sub_sin_le q)
      _ ≤ _ := by nlinarith [pow_pos hp 3]
  rw [show Real.cos q / Real.sin q - 1/q = (q*Real.cos q - Real.sin q)/(q*Real.sin q) by field_simp,
    abs_div, abs_mul]
  apply (div_le_iff₀ (mul_pos hp hs')).mpr
  exact H.trans (by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg |q|)])

lemma κfactor_bound : |κfactor| ≤ 4 := by
  unfold κfactor constK
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ (by positivity)]
  norm_num
  linarith [Real.two_le_pi]

theorem diffK_major {t δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : t ∈ window) (N : ℕ) :
    ‖diffK δ N t‖ ≤ if |t| < δ then 70 * ((N:ℝ) + 1) else 20 := by
  have hs : |Real.sin (ang N t)| ≤ 1 := Real.abs_sin_le_one _
  have hcc := κfactor_bound
  have htw : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2.le⟩
  split_ifs with H
  · apply (norm_sub_le _ _).trans
    have h1 : ‖centerWin.indicator (dirichlet N) t‖ ≤ 2*(N:ℝ)+1 := by
      by_cases h : t ∈ centerWin
      · simpa [h] using dirichlet_bound N t
      · simp only [indicator_of_notMem h, norm_zero] <;> positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    have h2 : |Real.sin (ang N t)| ≤ (N:ℝ)*(8*δ) := by
      apply Real.abs_sin_le_abs.trans
      simp only [ang, abs_mul, abs_of_pos Real.pi_pos]
      norm_num
      gcongr
      linarith [Real.pi_lt_four]
    calc
      _ ≤ 2*(N:ℝ)+1+(4*(2/δ))*((N:ℝ)*(8*δ)) :=
        add_le_add h1 (mul_le_mul (mul_le_mul hcc (kernel_small hd hd' t)
          (abs_nonneg _) (by norm_num)) h2 (abs_nonneg _) (by positivity))
      _ ≤ _ := by field_simp <;> nlinarith
  · have htpos : δ ≤ |t| := le_of_not_gt H
    have hn : t ≠ 0 := abs_pos.mp (hd.trans_le htpos)
    have hk := kernel_middle hd htpos htw
    by_cases hc : t ∈ centerWin
    · have hθ : |π*t| ≤ π/2 := by
        rcases hc with ⟨h1,h2⟩
        rw [abs_le]; constructor <;> nlinarith [Real.pi_pos]
      have hA : |Real.cos (π*t) / Real.sin (π*t) - κfactor * kernel δ t| ≤ 4 + 4 * 2 := by
        rw [show Real.cos (π*t) / Real.sin (π*t) - κfactor * kernel δ t =
          (Real.cos (π*t)/Real.sin (π*t)-1/(π*t)) + (-κfactor)*(kernel δ t-constK/t) by
          unfold κfactor constK
          have := Real.pi_pos
          field_simp
          all_goals ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_neg]
        exact add_le_add (cot_error hθ (mul_ne_zero Real.pi_pos.ne' hn))
          (mul_le_mul hcc hk (abs_nonneg _) (by norm_num))
      unfold diffK
      rw [indicator_of_mem hc, dirichlet_id _ hc hn, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      rw [show Real.cos (ang N t) + Real.sin (ang N t) * (Real.cos (π*t) / Real.sin (π*t)) -
          κfactor*kernel δ t*Real.sin (ang N t) = Real.cos (ang N t) +
          Real.sin (ang N t)*(Real.cos (π*t)/Real.sin (π*t)-κfactor*kernel δ t) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      refine (add_le_add (Real.abs_cos_le_one _) (mul_le_mul hs hA (abs_nonneg _) zero_le_one)).trans ?_
      norm_num
    · have htl : 1/2 ≤ |t| := by unfold centerWin at hc; grind
      unfold diffK
      rw [indicator_of_notMem hc, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have he : |constK/t| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr hn)]
        unfold constK
        norm_num
        linarith
      have hQ : |kernel δ t| ≤ 3 := by rw [abs_le] at *; grind
      exact (mul_le_mul (mul_le_mul hcc hQ (abs_nonneg _) (by norm_num)) hs
        (abs_nonneg _) (by norm_num)).trans (by norm_num)

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Good
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # GoodBound from the dyadic lemma -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

private lemma center_sub : centerWin ⊆ window := by
  unfold centerWin window; grind

lemma sumReal_integral (ρ : ℝ → ℝ) (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (B : ℝ) (hb : ∀ x, ρ x ≤ B) (hp : Periodic ρ 1) (N : ℕ) (x : ℝ) :
    sumReal (fun y => (ρ y : ℂ)) N x =
      ∫ t in window, (ρ (x-t):ℂ) * centerWin.indicator (dirichlet N) t := by
  have hterm (n : ℤ) :
      (∫ y, (ρ y:ℂ) * phase (-n:ℤ) y ∂μ₁) * phase n x =
        ∫ t in centerWin, (ρ (x-t):ℂ) * phase n t := by
    let p (y : ℝ) := modρ ρ (-n:ℤ) y * phase n x
    have hpp : Periodic p 1 := by
      intro w
      simp only [p,modρ,hp w,phase_periodic (-n) w]
    have H (t : ℝ) : p (x-t) = (ρ (x-t) : ℂ) * phase n t := by
      dsimp only [p, modρ]; push_cast
      rw [mul_assoc, mul_comm (phase _ _), ← phase_sub,
        show x-(x-t)=t by ring]
    rw [← integral_mul_const]
    change (∫ y, p y ∂μ₁) = _
    simp_rw [← H]
    have HH := seg_translate_scale_rev p x (by norm_num : (-(1/2):ℝ)≤1/2)
      (by norm_num : (0:ℝ)<1)
    simp only [one_mul, inv_one, one_smul] at HH
    rw [show x-(-(1/2):ℝ) = (x-1/2)+1 by ring, seg_period_unit p hpp] at HH
    simpa only [centerWin, neg_div] using HH.symm
  have hxρ : Measurable fun t => (ρ (x-t):ℂ) :=
    Complex.continuous_ofReal.measurable.comp (hρ.comp (by fun_prop))
  have heq (t : ℝ) : (ρ (x-t):ℂ)*centerWin.indicator (dirichlet N) t =
      centerWin.indicator (fun t => (ρ (x-t):ℂ)*dirichlet N t) t := by
    by_cases ht : t ∈ centerWin <;> simp [ht]
  unfold sumReal
  simp_rw [hterm,heq]
  rw [setIntegral_indicator (show MeasurableSet centerWin from measurableSet_Ico), inter_eq_right.mpr center_sub]
  unfold dirichlet
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  intro n _
  refine seg_integrable _ (show Measurable (fun t => (ρ (x-t):ℂ)*phase n t)
    from hxρ.mul (phase_cont n).measurable) B _ _ fun t _ => ?_
  simp only [norm_mul, phase_unimod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (h0 _), mul_one]
  exact hb _

private instance instIsFiniteMeasureRealRestrictVolumeWindow : IsFiniteMeasure (volume.restrict window) :=
  show IsFiniteMeasure (volume.restrict (Ico (-1:ℝ) 1)) from inferInstance

lemma kernel_compare_result (ρ : ℝ → ℝ) (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (B : ℝ) (hb : ∀ x, ρ x ≤ B) (hp : Periodic ρ 1)
    (hm : (∫ x, ρ x ∂μ₁) ≤ 1) (N J : ℕ)
    (hJ : 140 * ((N:ℝ)+1) * B * side J ≤ 1) (x : ℝ) :
    ENNReal.ofReal ‖sumReal (fun y => (ρ y:ℂ)) N x‖ ≤ 41 + 4 * maxConvK ρ J x := by
  let d := side J
  have hd := side_pos J
  have hd' := side_le J
  have hB : 0 ≤ B := le_trans (h0 0) (hb 0)
  let u : ℝ := N
  let w (t : ℝ) := ρ (x-t)
  let V (t : ℝ) : ℂ := kernel d t • modρ ρ u (x-t)
  have hwm : Measurable w := hρ.comp (by fun_prop)
  have hw (t : ℝ) : 0 ≤ w t := h0 _
  have hwB (t : ℝ) : w t ≤ B := hb _
  have hwi (a b) : IntervalIntegrable w volume a b :=
    interval_integrable w hwm B (fun t => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hw t)] using hwB t) a b
  have hw' : IntegrableOn w window :=
    Integrable.of_bound hwm.aestronglyMeasurable B (ae_of_all _ fun t => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hw t)] using hwB t)
  have hmass : (∫ t in window, w t) ≤ 2 := by
    have H := seg_translate_scale_rev ρ x (by norm_num : (-1:ℝ) ≤ 1)
      (by norm_num : (0:ℝ)<1)
    simp only [one_mul, inv_one, one_smul, sub_neg_eq_add] at H
    change (∫ t in Ico (-1:ℝ) 1, ρ (x-t)) ≤ 2
    have h := seg_period_int ρ hp (interval_integrable ρ hρ B (fun t => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (h0 t)] using hb t)) (x-1) 2
    rw [H, show x+1=x-1+(↑(2:ℕ) : ℝ) by norm_num; ring, h]
    simp <;> linarith
  have hVi : IntegrableOn V window := by
    have hVm : Measurable V := (kernel_measurable _).smul
      ((measurable_mod hρ u).comp (by fun_prop))
    apply Integrable.of_bound hVm.aestronglyMeasurable ((2/d)*B)
    apply ae_of_all
    intro t
    dsimp only [V]
    rw [norm_smul, norm_mod h0]
    exact mul_le_mul (kernel_small hd hd' _) (hb _) (h0 _) (div_nonneg (by norm_num) hd.le)
  let c := phase (-u) x
  let A : ℝ → ℂ := fun t => (w t:ℂ)* ↑(κfactor * kernel d t * Real.sin (ang u t))
  have hA (t) : A t = ↑((-κfactor)*(c * V t).im) := by
    have heq : c * V t = ↑(kernel d t)* (w t:ℂ) * phase u (-t) := by
      simp only [V,c,modρ,w,sub_eq_add_neg, phase_add, Complex.real_smul]
      have H : phase (-u) x * phase u x = 1 := by rw [← phase_freq_add]; simp [phase]
      linear_combination ↑(kernel d t) * (↑(ρ (x + -t)):ℂ) * phase u (-t) * H
    rw [heq, phase_trig]
    simp [A, ang, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring
  have hiA : IntegrableOn A window := by

    have h : Integrable (fun t => c * V t) (volume.restrict window) := hVi.const_mul _
    rw [show A = _ from funext hA]
    exact Integrable.ofReal (h.im.const_mul _)
  have heA : (∫ t in window, A t) = ↑((-κfactor)*(c * convK (modρ ρ u) x J).im) := by
    simp_rw [hA]
    rw [integral_complex_ofReal, integral_const_mul]
    have h : Integrable (fun t => c * V t) (volume.restrict window) := hVi.const_mul _
    have hh := integral_im h
    change (∫ t in window, (c * V t).im) = (∫ t in window, c * V t).im at hh
    rw [hh, integral_const_mul]; rfl
  let T (t : ℝ) := (w t:ℂ) * centerWin.indicator (dirichlet N) t
  have hiT : IntegrableOn T window := by
    have h : Measurable T := (Complex.continuous_ofReal.measurable.comp hwm).mul
      ((dirichlet_cont _).measurable.indicator measurableSet_Ico)
    apply Integrable.of_bound h.aestronglyMeasurable (B*(2*N+1))
    apply ae_of_all
    intro t
    simp only [T, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw t)]
    apply mul_le_mul (hwB _) ?_ (norm_nonneg _) hB
    by_cases ht : t ∈ centerWin
    · simpa [ht] using dirichlet_bound N t
    · simp only [indicator_of_notMem ht, norm_zero] <;> positivity
  let M := (70:ℝ) * ((N:ℝ)+1)
  let S : Set ℝ := Ico (-d) d
  have hSm : MeasurableSet S := measurableSet_Ico
  have hSw : S ⊆ window := Ico_subset_Ico (neg_le_neg hd') hd'
  let W (t : ℝ) := S.indicator (fun _ => M*B) t
  have hiW : IntegrableOn W window := (integrable_const _).indicator hSm
  have heW : (∫ t in window, W t) ≤ 1 := by
    dsimp only [W]
    rw [setIntegral_indicator hSm, inter_eq_right.mpr hSw, setIntegral_const,
      Real.volume_real_Ico_of_le (by dsimp only [d] <;> linarith), smul_eq_mul]
    dsimp only [M,d]
    linarith
  have hei :
      ‖(∫ t in window, T t) - ∫ t in window, A t‖ ≤ 41 := by
    rw [← integral_sub hiT hiA]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ t in window, (20*w t + W t) := by
        apply integral_mono_ae (hiT.sub hiA).norm ((hw'.const_mul (20:ℝ)).add hiW)
        filter_upwards [ae_restrict_mem (show MeasurableSet window from measurableSet_Ico)]
          with t ht
        have hk : ‖T t - A t‖ = w t * ‖diffK d N t‖ := by
          dsimp only [T,A, diffK,u]
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw t)]
        change ‖T t - A t‖ ≤ 20*w t+W t
        have HH := diffK_major hd hd' ht N
        rw [hk]
        by_cases htd : |t| < d
        · rw [ite_eq_left (show |t| < side J from htd)] at HH
          have hs : t ∈ S := ⟨(abs_lt.mp htd).1.le,(abs_lt.mp htd).2⟩
          rw [show W t = M*B from indicator_of_mem hs _]
          change _ ≤ M at HH
          have : 0 ≤ M := by dsimp [M] <;> positivity
          have := mul_le_mul (hwB t) HH (norm_nonneg _) hB
          nlinarith [hw t]
        · rw [ite_eq_right (show ¬ |t| < side J from htd)] at HH
          have : 0 ≤ W t := by
            by_cases h : t ∈ S
            · rw [show W t = M*B from indicator_of_mem h _]
              dsimp [M] <;> positivity
            · rw [show W t = 0 from indicator_of_notMem h _]
          nlinarith [hw t]
      _ ≤ 41 := by rw [integral_add (hw'.const_mul (20:ℝ)) hiW, integral_const_mul]; linarith
  have hbound : ‖sumReal (fun y => (ρ y:ℂ)) N x‖ ≤ 41 + 4 * ‖convK (modρ ρ u) x J‖ := by
    rw [sumReal_integral ρ hρ h0 B hb hp]
    change ‖∫ t in window, T t‖ ≤ _
    have hh := le_trans (norm_sub_norm_le (∫ t in window, T t) (∫ t in window, A t)) hei
    rw [heA, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg] at hh
    have H1 := Complex.abs_im_le_norm (c * convK (modρ ρ u) x J)
    rw [norm_mul, show ‖c‖=1 from phase_unimod _ _, one_mul] at H1
    have := mul_le_mul κfactor_bound H1 (abs_nonneg _) (by norm_num)
    linarith
  apply (ENNReal.ofReal_le_ofReal hbound).trans
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
  have Hle := le_iSup (fun n : ℤ => ENNReal.ofReal ‖convK (modρ ρ n) x J‖) (N:ℤ)
  simp only [Int.cast_natCast] at Hle
  norm_num

  gcongr
  rw [← ofReal_norm]; exact Hle


theorem AffineTreeBound.realGoodBound (h : AffineTreeBound) : RealGoodBound := by
  obtain ⟨C, hC, h⟩ := h
  let D := 100 + 64*C
  refine ⟨D, (show 0 ≤ 100+64*C by positivity), ?_⟩
  filter_upwards [h] with j hj
  intro ρ hρ hp h0 hm hb
  let B := Real.exp ((2:ℝ)^j)
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨G,hG,hGs,hGc,hGd⟩ :=
    density_good_set ρ hρ hp h0 B hb hm (((j:ℝ)+1)^3) (by positivity)
  refine ⟨G,hG,hGc.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · have hn : (1:ℝ) ≤ (j:ℝ)+1 := by simp
    apply div_le_div₀
    all_goals first
      | dsimp [D]; positivity
      | positivity
      | dsimp [D]; linarith
      | gcongr; norm_num
  rw [μ₁, Measure.restrict_restrict hG, inter_eq_left.mpr hGs]
  let Y (N : ℕ) (x : ℝ) := ENNReal.ofReal ‖sumReal (fun y => (ρ y:ℂ)) N x‖
  let Ym (n : ℕ) (x : ℝ) := ⨆ N : ℕ, ⨆ (_ : N ≤ n), Y N x
  have hYm (n : ℕ) : Measurable (Ym n) := by
    refine Measurable.iSup fun N => Measurable.iSup fun _ => ?_
    refine Measurable.ennreal_ofReal (Measurable.norm (Continuous.measurable ?_))
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul (phase_cont _)
  have hYm_m : Monotone Ym := fun n m h x => iSup_le fun k => iSup_le fun hk =>
    le_iSup₂ (f:=fun N (_h : N ≤ m) => Y N x) k (le_trans hk h)
  have hmax (x : ℝ) : maxReal (fun y => (ρ y:ℂ)) x ≤ ⨆ n, Ym n x := by
    refine iSup_le fun n =>
      (le_iSup₂ (f := fun N (_h : N ≤ n) => Y N x) n le_rfl).trans (le_iSup (fun n => Ym n x) n)
  refine (lintegral_mono hmax).trans ?_
  rw [lintegral_iSup hYm hYm_m]
  refine iSup_le fun n => ?_
  have Hs : Tendsto side atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨J,hJ⟩ := ((show Tendsto (fun j => 140*((n:ℝ)+1)*B*side j) atTop (𝓝 0) by
    simpa only [mul_zero] using Hs.const_mul (140*((n:ℝ)+1)*B)).eventually
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).exists
  change 140*((n:ℝ)+1)*B*side J < 1 at hJ
  have HL : (∫⁻ x in G, maxConvK ρ J x) ≤ 16 * ENNReal.ofReal (C*(2:ℝ)^j) :=
    convolution_cost hρ h0 B hb G hG hGs _ J
      (fun s hs a _ => hj ρ hρ hp h0 hm hb J G hG hGd a s hs.1 hs.2.le)
  have HE (x : ℝ) : Ym n x ≤ 41 + 4 * maxConvK ρ J x := by
    refine iSup_le fun k => iSup_le fun hk =>
      kernel_compare_result ρ hρ h0 B hb hp hm k J (le_trans ?_ hJ.le) x
    have := side_pos J
    gcongr
  refine (lintegral_mono HE).trans ?_
  rw [lintegral_add_left measurable_const,
    lintegral_const_mul _ (show Measurable (maxConvK ρ J) from measurable_maxConvK hρ J),
    setLIntegral_const]
  have hv : volume G ≤ 1 := (measure_mono hGs).trans (by simp [unitInt])
  calc
    _ ≤ 41 + 4*(16*ENNReal.ofReal (C*(2:ℝ)^j)) :=
      add_le_add (mul_le_of_le_one_right zero_le hv) (mul_le_mul_right HL _)
    _ = ENNReal.ofReal (41 + 4*(16*(C*(2:ℝ)^j))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (show (0:ℝ)≤4 by norm_num),
        ENNReal.ofReal_mul (show (0:ℝ)≤16 by norm_num)]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      dsimp [D]
      have H : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      linarith)

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Almost everywhere Fourier convergence in L log L
-/

open MeasureTheory Filter Set
open scoped Topology

namespace OAI

namespace FourierLLogL

theorem main_of_grid (h : Dyadic.GridBound) {f : Torus → ℂ} (hf : MemLLogL f) :
    ∃ E : Set Torus, MeasurableSet E ∧ circleMeasure E = 0 ∧ ∀ x ∉ E,
      Tendsto (fun N : ℕ ↦ symmetricPartialSum f N x) atTop (𝓝 (f x)) :=
  h.unitTreeBound.affine.realGoodBound.goodBound.main_bound_consequence hf
end FourierLLogL

namespace FourierLLogL
/-- Almost everywhere convergence in L log L, all symmetric cutoffs. -/
theorem almost_everywhere_fourier_convergence (f : Torus → ℂ) (hf : MemLLogL f) :
    ∃ E : Set Torus, MeasurableSet E ∧ circleMeasure E = 0 ∧ ∀ x ∉ E,
      Tendsto (fun N : ℕ ↦ symmetricPartialSum f N x) atTop (𝓝 (f x)) :=
    main_of_grid Dyadic.gridProof hf

end FourierLLogL

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_PaperMain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open MeasureTheory Filter
open scoped BigOperators Topology

namespace OAI.FourierLLogL

theorem paperMain_oai (f : AddCircle (2 * Real.pi) → ℂ)
    (hfm : AEStronglyMeasurable f AddCircle.haarAddCircle)
    (hfi : Integrable (fun x ↦ ‖f x‖ * Real.log (2 + ‖f x‖))
      AddCircle.haarAddCircle) :
    ∃ E : Set (AddCircle (2 * Real.pi)),
      MeasurableSet E ∧ AddCircle.haarAddCircle E = 0 ∧ ∀ x ∉ E,
        Tendsto
          (fun N : ℕ ↦
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierCoeff f k * fourier k x)
          atTop (𝓝 (f x)) := by
  simpa only [circleMeasure, symmetricPartialSum] using
    (almost_everywhere_fourier_convergence f ⟨hfm, hfi⟩)

end OAI.FourierLLogL
end

theorem solution : type_of% @OAI.FourierLLogL.paperMain_oai := @OAI.FourierLLogL.paperMain_oai
