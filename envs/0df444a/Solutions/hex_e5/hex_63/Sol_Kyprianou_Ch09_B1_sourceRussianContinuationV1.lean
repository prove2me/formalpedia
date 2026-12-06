-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianContinuationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T23:50:56.442236+00:00
-- url     : https://prove2.me/submissions/fc8d19f3-5e7d-4f5a-968d-ce110d5c200d

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_ba.hex_be.Thm_Kyprianou_Ch09_B1_sourceBVGoodPathsV1
import Theorems.hex_45.hex_51.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedStateLawV1
import Theorems.hex_75.hex_c6.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedKernelFactorV1
import Theorems.hex_d3.hex_b3.Thm_Kyprianou_Ch09_B1_sourceRussianResolventVerificationV1
import Theorems.hex_cb.hex_4a.Thm_Kyprianou_Ch09_B1_sourceRussianNoPriorRewardV1
import Theorems.hex_e3.hex_05.Thm_Kyprianou_Ch09_B1_sourceFirstDrawdownContactBVV1
import Theorems.hex_de.hex_8e.Thm_Kyprianou_Ch09_B1_sourceRussianBVIntegrableEnvelopeV1
import Theorems.hex_eb.hex_95.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedRewardAEMeasurableV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- Sound optimality verification in the positive-barrier case from the
actual original-measure clock kernel. Works for negative ψ(1) too. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (q x z : ℝ) (W : ℝ → ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hq : ψ 1 < q) (hq0 : 0 < q) (hx : 0 ≤ x) (hW : IsScale ψ q W)
    (hZ : Continuous (scaleZ q W))
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (hFresh : ∀ a ≥ 0,
      (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂(P.map (fun w s => X s w))) =
        ENNReal.ofReal (Real.exp a * scaleZ q W (z-a)))
    (hτ : AdmissibleFiniteStop P F (firstStrictReflectedAbove X x z)) :
    russianValue P F X q x = Real.exp x * scaleZ q W (z-x) ∧
      (∫ w, russianGain X q x (firstStrictReflectedAbove X x z) w ∂P) =
        Real.exp x * scaleZ q W (z-x) := by
  let τstar := firstStrictReflectedAbove X x z
  let K := fun w t => H ((x,fun s => X s w),t)
  obtain ⟨hXm,hGood⟩ := sourceBVGoodPathsV1 P F X ψ d S J hX hBV
  have hHit := sourceFirstDrawdownContactBVV1 P F X ψ d S J x z hX hBV hτ.2
  obtain ⟨B,hBi,hBd⟩ := sourceRussianBVIntegrableEnvelopeV1 P X ψ d S J q x hBV hq hq0.le
  have hI (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleFiniteStop P F τ) :
      Integrable (russianGain X q x τ) P := by
    have hM := sourceRussianStoppedRewardAEMeasurableV1 P F X ψ d S J q x hX hBV hx τ hτ.1
    apply Integrable.mono' hBi hM.aestronglyMeasurable
    filter_upwards [hBd] with w hw
    have hg : 0 ≤ russianGain X q x τ w := by
      unfold russianGain
      split
      · rfl
      · exact Real.exp_nonneg _
    rw [Real.norm_of_nonneg hg]
    exact hw τ
  have hCase (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleFiniteStop P F τ) := by
    obtain ⟨hUm,hVm,hUL⟩ := sourceRussianStoppedStateLawV1 P F X ψ d S J x hx hX hBV τ hτ
    exact sourceRussianStoppedKernelFactorV1 P X τ hτ.2 q x z W hq0 hZ hXm hGood H hHm hH
      hUm hVm hUL hFresh
  haveI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq0
  have hL : Measurable (fun f => ∫⁻ t, H ((x,f),t) ∂expMeasure q) :=
    (hHm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have hFull : (∫⁻ w, ∫⁻ t, K w t ∂expMeasure q ∂P) =
      ENNReal.ofReal (Real.exp x * scaleZ q W (z-x)) := by
    have he := hFresh x hx
    rw [lintegral_map hL (measurable_pi_lambda _ hXm)] at he
    exact he
  have hLast : ∀ᵐ w ∂P,
      (∫⁻ t in Ioi ((τstar w).untopD (0 : ℝ≥0)).val, K w t ∂expMeasure q) =
      ∫⁻ t, K w t ∂expMeasure q := by
    filter_upwards [hτ.2,hGood] with w hw hg
    let T := (τstar w).untopD 0
    have he : τstar w = (T : WithTop ℝ≥0) := by
      change τstar w = (↑((τstar w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0)
      lift τstar w to ℝ≥0 using hw with n
      rfl
    exact sourceRussianNoPriorRewardV1 X w q x z hq0 T he (K w)
      (fun t _ => hH (fun s => X s w) hg.1 hg.2.1 hg.2.2 x t)
  exact sourceRussianResolventVerificationV1 P F X q x z W hq0.le hW.2.2.1 hW.2.1
    (expMeasure q) K τstar hτ hHit hI (fun τ hh => (hCase τ hh).1)
    (fun τ hh => (hCase τ hh).2) hFull hLast
