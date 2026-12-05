-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualFiniteHorizonMarkedCompensationAmbientV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:42:53.074938+00:00
-- url     : https://prove2.me/submissions/60047b21-8ce4-4446-977b-0548d4378346

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_b6.hex_fd.Thm_AvramDividend_Classical_originalLevyNonnegativeStoppedMarkCompensation
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space
import Theorems.hex_1c.hex_08.Thm_Kyprianou_Ch08_StageB_markedProductIntegralOfClockAgreement
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ}
    (X : AvramDividend.Classical.SpectrallyNegativeLevy P F) [SFinite X.ν]
    (T : ℝ≥0)
    (g : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞)
    (hg : Measurable[F.rightCont.predictable.prod inferInstance] g) :
    let Λ := ((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun w =>
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t w -
        Function.leftLim (fun u : ℝ≥0 => X.X u w) t ≠ 0}).map
        (fun t => (t, X.X t w - Function.leftLim (fun u : ℝ≥0 => X.X u w) t)))
    (∫⁻ w, ∫⁻ p in Iic T ×ˢ (univ : Set ℝ), g ((p.1,w),p.2) ∂(NX w) ∂P) =
      ∫⁻ t in Iic T, ∫⁻ w, ∫⁻ z, g ((t,w),z) ∂X.ν ∂P ∂Λ := by
  intro Λ NX
  have hP := AvramDividend.Classical.avram_p3_b_bvjump_original_predictable_le_product_space F
  have hProd : F.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ) ≤
      (inferInstance : MeasurableSpace ((ℝ≥0 × Ω) × ℝ)) := by
    change F.rightCont.predictable.comap Prod.fst ⊔ (inferInstance : MeasurableSpace ℝ).comap Prod.snd ≤ _
    exact sup_le_sup (MeasurableSpace.comap_mono hP) le_rfl
  have hg0 : Measurable g := hg.mono hProd le_rfl
  obtain ⟨μ,_,hμ,hComp⟩ := AvramDividend.Classical.originalLevyNonnegativeStoppedMarkCompensation X T
  have hC := Kyprianou.Ch08.StageB.markedProductIntegralOfClockAgreement
    F.rightCont.predictable inferInstance hP μ
    ((((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal).prod P)
    (X.ν.restrict (Iio 0)) hμ g hg
  have hn : X.ν.restrict (Iio 0) = X.ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    change X.ν {z : ℝ | ¬ z < 0} = 0
    simpa only [not_lt] using (show X.ν {z : ℝ | 0 ≤ z} = 0 from X.ν_Ici)
  have hΛ : Λ.restrict (Iic T) =
      ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal :=
    Kyprianou.Ch08.StageB.positivePhysicalClockAtomlessAndFiniteRestriction.2 T
  change (∫⁻ w, ∫⁻ p in Iic T ×ˢ (univ : Set ℝ), g ((p.1,w),p.2) ∂(NX w) ∂P) = _
  rw [hComp g hg, hC, hn, ← hΛ, lintegral_prod _ hg0.aemeasurable]
  exact lintegral_prod _ (hg0.lintegral_prod_right' (ν := X.ν)).aemeasurable
