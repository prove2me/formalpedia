-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.CxChart.PolyLog.integrable_chartAbsDens_log
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:19:18.754879+00:00
-- url     : https://prove2.me/submissions/c19e1b08-5cf2-4c2b-a1a9-4196dfa0d134

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_6e.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChartProjObjects
import Definitions.hex_95.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemChartComponents
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_87.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegrableChartAbsDensity
import Theorems.hex_92.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_PolyLog_bounded_part_finite
import Theorems.hex_c9.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_PolyLog_lintegral_lt_top
import Theorems.hex_ef.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Closed_ChartMassCompare_7c9fbe9dec32
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt GlobalTheory.CompanionTheory.Ar.Pub.CxComp Filter Topology
open ReciprocityTheory.AnForm.R (conePts)
open GlobalTheory.CompanionTheory.Ar.Pub.CxChart (chartSet chartComponents chartSection domCell absLogNorm)
open GroundTheory.Heights₂.Heights (chartProjMatrix chartWeight chartPot chartDens chartAbsDens)
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxChart GlobalTheory.CompanionTheory.Ar.Pub.CxChart.PolyLog
open Set GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open scoped ENNReal
variable {n : ℕ}
theorem solution :
    ∀ (n d : ℕ) (J : Ideal (MvPolynomial (Fin n) ℂ)) (A : Matrix (Fin d) (Fin n) ℂ)
    (f : MvPolynomial (Fin n) ℂ) (φ : Fin d → (Fin n → ℂ) → ℝ) (R C : ℝ),
    J.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = d →
    GroundTheory.Heights₂.Heights.ComplexSets.IsFiniteProjection J A → f ∉ J →
    (∀ i, GroundTheory.Heights₂.Heights.SmoothNear (GroundTheory.Heights₂.Heights.ComplexSets.zeroSet J) (φ i)) →
    Integrable (chartAbsDens J A
      ((Metric.closedBall 0 R).indicator fun x => |Real.log ‖MvPolynomial.eval x f‖| + C) φ) := by
  intro n d J A f φ R C hJ hdim hA hf hφ
  have hcont : Continuous fun x : Fin n → ℂ => eval x f := MvPolynomial.continuous_eval f
  have hgm : Measurable fun x : Fin n → ℂ => |Real.log ‖eval x f‖| + C :=
    ((Real.measurable_log.comp hcont.norm.measurable).abs).add_const C
  refine ⟨(SheetSumMeasurable.proof n d J A _ φ hJ hdim hA
    (hgm.indicator measurableSet_closedBall) hφ).2.aestronglyMeasurable, ?_⟩
  obtain ⟨K, hK, hDK⟩ := HilbertSamuel.Closed.ChartMassCompare n d J A φ R hJ hdim hA hφ

  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧
      ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ ≤ L * ‖WithLp.ofLp z‖ :=
    ⟨(n : ℝ) ^ (2⁻¹ : ℝ), by positivity, fun z => by
      simpa [dist_zero_right] using
        (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n => ℂ)).dist_le_mul (WithLp.ofLp z) 0⟩
  unfold HasFiniteIntegral
  refine (hDK _ hgm).trans_lt (ENNReal.mul_lt_top hK ?_)
  set S := zeroSetEuc J ∩ {z : EuclideanSpace ℂ (Fin n) | ‖z‖ ≤ L * R} with hSdef
  have hsub : zeroSetEuc J ∩ {z : EuclideanSpace ℂ (Fin n) |
      WithLp.ofLp z ∈ Metric.closedBall (0 : Fin n → ℂ) R} ⊆ S := by
    rintro z ⟨hz, hzB⟩
    refine ⟨hz, ?_⟩
    have : ‖WithLp.ofLp z‖ ≤ R := mem_closedBall_zero_iff.mp hzB
    exact (hL z).trans (mul_le_mul_of_nonneg_left this hL0)
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  have hSfin : μH[((2 * d : ℕ) : ℝ)] S < ⊤ := bounded_part_finite d (L * R) hJ hdim
  have hlog := lintegral_lt_top d f (L * R) hJ hdim hf
  have hcontE : Continuous fun z : EuclideanSpace ℂ (Fin n) => eval (fun i => z i) f :=
    (MvPolynomial.continuous_eval f).comp (PiLp.continuous_ofLp 2 _)
  have hFm : Measurable fun z : EuclideanSpace ℂ (Fin n) => Real.log ‖eval (fun i => z i) f‖ :=
    Real.measurable_log.comp hcontE.norm.measurable
  have hle : ∀ z : EuclideanSpace ℂ (Fin n),
      ‖|Real.log ‖eval (WithLp.ofLp z) f‖| + C‖ₑ ≤
        ‖Real.log ‖eval (fun i => z i) f‖‖ₑ + ‖C‖ₑ := by
    intro z
    refine (enorm_add_le _ _).trans ?_
    have : ‖|Real.log ‖eval (WithLp.ofLp z) f‖|‖ₑ = ‖Real.log ‖eval (fun i => z i) f‖‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_abs]
    rw [this]
  refine lt_of_le_of_lt (lintegral_mono fun z => hle z) ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.add_lt_top.mpr ⟨hlog, ENNReal.mul_lt_top enorm_lt_top hSfin⟩
