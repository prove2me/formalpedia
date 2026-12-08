-- Prove2me | solution 1 for LoeffenRenaud2010.main_results
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:15:05.906039+00:00
-- url     : https://prove2.me/submissions/3020b742-ef76-4044-bdf3-c37e5f16170e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_14.hex_36.Thm_LoeffenRenaud2010_theorem11
import Theorems.hex_d4.hex_3a.Thm_LoeffenRenaud2010_theorem12
import Theorems.hex_45.hex_01.Thm_LoeffenRenaud2010_lemma21
import Theorems.hex_6c.hex_83.Thm_LoeffenRenaud2010_lemma22
import Theorems.hex_bc.hex_26.Thm_LoeffenRenaud2010_lemma23
import Theorems.hex_25.hex_38.Thm_LoeffenRenaud2010_lemma31
import Theorems.hex_56.hex_eb.Thm_LoeffenRenaud2010_lemma32
import Theorems.hex_c1.hex_50.Thm_LoeffenRenaud2010_lemma41
import Theorems.hex_9e.hex_2a.Thm_LoeffenRenaud2010_lemma42
import Theorems.hex_4d.hex_b1.Thm_LoeffenRenaud2010_lemma51
import Theorems.hex_7d.hex_74.Thm_LoeffenRenaud2010_lemma52
import Theorems.hex_00.hex_b2.Thm_LoeffenRenaud2010_appendix_deficit
import Theorems.hex_8f.hex_bb.Thm_LoeffenRenaud2010_tail_example
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false


theorem solution :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν)),
      (LoeffenRenaud2010.finiteMean X.ν →
      (0 < X.σ ∨ X.ν (Iio (0 : ℝ)) = ⊤ ∨
        (X.ν (Iio (0 : ℝ)) < ⊤ ∧
          K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q ≤ X.drift)) →
      IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K) ∧
        LoeffenRenaud2010.barrierOptimal X q S K (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K)) ∧
    (LoeffenRenaud2010.finiteMean X.ν → X.σ = 0 →
      X.ν (Iio (0 : ℝ)) < ⊤ →
      X.drift < K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q →
      LoeffenRenaud2010.runOptimal X q S K) ∧
    (¬ LoeffenRenaud2010.finiteMean X.ν → LoeffenRenaud2010.runOptimal X q S K)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν)),
      ContDiffOn ℝ 1 W (Ioi 0) ∧
      LoeffenRenaud2010.LogConvex (deriv W)) ∧
  (∀ (f u : ℕ → ℝ) (h0 : f 0 = 0)
    (hf : LoeffenRenaud2010.LogConvexSeq f 1)
    (hu0 : u 0 = 1)
    (hu : ∀ n : ℕ, 0 < n →
      u n = ∑ k ∈ Finset.Icc 1 n, u (n-k) * f k),
      LoeffenRenaud2010.LogConvexSeq u 0) ∧
  (∀ (f : ℝ → ℝ)
    (hmeas : Measurable (fun x : ℝ => if 0 < x then f x else 0))
    (hLC : LoeffenRenaud2010.LogConvex f)
    (hbound : ∃ M : ℝ, ∀ x > (0 : ℝ), f x ≤ M)
    (hLaplace : ∃ l₀ : ℝ, ∀ l > l₀,
      IntegrableOn (fun x => Real.exp (-l*x) * f x) (Ioi 0)),
      ∃ z : ℝ → ℝ, LoeffenRenaud2010.LogConvex z ∧
      (∀ x ≥ (0 : ℝ),
        Summable (fun n : ℕ => LoeffenRenaud2010.renewalPower f n x) ∧
        IntervalIntegrable z volume 0 x ∧
        (∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x) =
          1 + ∫ s in (0 : ℝ)..x, z s)) ∧
  ((∀ f : ℝ → ℝ, DifferentiableOn ℝ f (Ioi 0) →
      (LoeffenRenaud2010.LogConvex (deriv f) ↔
        ∀ h > (0 : ℝ), LoeffenRenaud2010.LogConvex (fun x => f (x+h)-f x))) ∧
    (∀ (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ),
      DifferentiableOn ℝ f (Ioi 0) →
      (∀ n, DifferentiableOn ℝ (g n) (Ioi 0)) →
      (∀ x > (0 : ℝ), Tendsto (fun n => g n x) atTop (𝓝 (f x))) →
      (∀ n, LoeffenRenaud2010.LogConvex (deriv (g n))) →
      LoeffenRenaud2010.LogConvex (deriv f))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν),
      (∀ x ≥ (0 : ℝ),
      Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1
        (fun _ _ => 0)) P) ∧
    (∀ b x : ℝ, 0 ≤ x → x ≤ b →
      Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1
        (barrierStrategy X x b)) P)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1),
      ∀ b x : ℝ, 0 ≤ b → 0 ≤ x →
      LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
      LoeffenRenaud2010.strategyValue X q x S K (barrierStrategy X x b) =
        (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b x : EReal)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1),
      (∀ R > (0 : ℝ), ¬ MonotoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi R)) ∧
      IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hlc : LoeffenRenaud2010.LogConvex (deriv W)),
      IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K) ∧
      (∃ a : ℝ, 0 ≤ a ∧ MonotoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioo 0 a) ∧
        AntitoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi a)) ∧
      AntitoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ)
    (hadm : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.admissible X x (D x))
    (hv : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.strategyValue X q x S K (D x) = (v x : EReal))
    (hneg : ∀ x < (0 : ℝ), v x = S+K*x)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative v)
    (hzero : S ≤ v 0)
    (hHJB : ∀ x > (0 : ℝ), 1 ≤ deriv v x ∧
      LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ)),
      ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.valueFunction X q x S K = (v x : EReal)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative W),
      ∀ x > (0 : ℝ), X.GeneratorIntegrable W x ∧
      X.generator W x - q*W x = 0 ∧
      X.GeneratorIntegrable (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x ∧
      X.generator (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x - q*(LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x = 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (φ : ℝ) (hφ : 0 < φ)
    (hroot : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ),
      (∀ x ≥ (0 : ℝ),
      (∫ ω, LoeffenRenaud2010.discountedTerminal X q x 0 1
        (fun _ _ => 0) ω ∂P) =
      x - (LoeffenRenaud2010.meanRate X) * LoeffenRenaud2010.integratedScale W x +
        q * (∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z) -
        (q-φ*(LoeffenRenaud2010.meanRate X))/φ^2 * W x) ∧
    Tendsto (fun x : ℝ => ∫ ω,
      LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) ω ∂P)
        atTop (𝓝 0)) ∧
  (∀ l : ℝ, 0 < l → l < 1 →
      let a := 1/(1-l)
      let T := fun x : ℝ => if x < a then Real.exp (2-x) else Real.exp (1-l*x)
      let p := fun x : ℝ => if x < a then Real.exp (2-x) else l*Real.exp (1-l*x)
      let ν := volume.withDensity (fun y : ℝ => if y < 0 then ENNReal.ofReal (p (-y)) else 0)
      LoeffenRenaud2010.LogConvex T ∧
      (∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν) < ⊤ ∧
      ν (Ici (0 : ℝ)) = 0 ∧
      (∀ x > (0 : ℝ), LoeffenRenaud2010.jumpTail ν x = T x) ∧
      ¬ (∃ g : ℝ → ℝ, LoeffenRenaud2010.LogConvex g ∧
        Measurable (fun y : ℝ => if 0 < y then g y else 0) ∧
        ν = volume.withDensity (fun y : ℝ => if y < 0 then ENNReal.ofReal (g (-y)) else 0))) := by
  exact ⟨@LoeffenRenaud2010.theorem11,
    @LoeffenRenaud2010.theorem12,
    @LoeffenRenaud2010.lemma21,
    @LoeffenRenaud2010.lemma22,
    @LoeffenRenaud2010.lemma23,
    @LoeffenRenaud2010.lemma31,
    @LoeffenRenaud2010.lemma32,
    @LoeffenRenaud2010.lemma41,
    @LoeffenRenaud2010.lemma42,
    @LoeffenRenaud2010.lemma51,
    @LoeffenRenaud2010.lemma52,
    @LoeffenRenaud2010.appendix_deficit,
    @LoeffenRenaud2010.tail_example⟩
