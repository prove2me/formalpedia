-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibPt.hess_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:48:10.722953+00:00
-- url     : https://prove2.me/submissions/136cd651-e4c5-4505-bc63-f94d363b8c89

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_f9.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogSineMongeAmpereNormalizedStatement
import Definitions.hex_fe.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHolomorphicNormalFrameStatement
import Definitions.hex_b1.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalUnitaryNormalFrame2x2Statement
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralNormSqMobDMulCompMobStatement
import Definitions.hex_f0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusChangeOfVariablesPairStatement
import Definitions.hex_f9.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticAtMobiusDetJacobianEqStatement
import Definitions.hex_9d.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusPairAnalyticDetJacobianEqStatement
import Definitions.hex_84.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogSineMongeAmpereIntegral
import Theorems.hex_9d.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_analyticAt_coord
import Theorems.hex_0f.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_analyticAt_den
import Theorems.hex_21.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_analyticAt_det
import Theorems.hex_ef.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_analyticAt_mob
import Theorems.hex_7c.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_analyticAt_mobD
import Theorems.hex_8a.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_xiPot_frame
import Theorems.hex_80.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_contDiffAt_frame_entry
import Theorems.hex_23.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_contDiffAt_xiPot
import Theorems.hex_f9.hex_80.Thm_GlobalTheory_T_log_sine_mobius_transform
import Theorems.hex_f8.hex_02.Thm_P2M_ReciprocityTheory_AnForm_A_hessC_congr__aa19fc468bd1
import Theorems.hex_b1.hex_5c.Thm_PositivityTheory_Xgp_fib_hess_J_comp
import Theorems.hex_07.hex_38.Thm_ReciprocityTheory_AnForm_A_hessC_add_log_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibPt
namespace GlobalTheory.CompanionTheory.Ar.PB.FibPt
theorem _root_.solution {D d : ℕ} (G g : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) {T : (Fin D → ℂ) → (Fin d → ℂ)}
    {z₀ : Fin D → ℂ} (hT : AnalyticAt ℂ T z₀) (i : Fin D) (hG : ∀ᶠ y' in 𝓝 (T z₀), (G y').PosDef)
    (hC : ∀ p q, ContDiffAt ℝ 2 (fun y' => G y' p q) (T z₀)) (hg : ∀ p q, Differentiable ℂ fun y' => g y' p q)
    (hu : IsUnit (g (T z₀)).det) (hd : den (g (T z₀)) (z₀ i) ≠ 0) :
    ContDiffAt ℝ 2 (fun z => xiPot ((g (T z))ᴴ * G (T z) * g (T z)) (z i)) z₀ ∧
    ContDiffAt ℝ 2 (fun z => xiPot (G (T z)) (mob (g (T z)) (z i))) z₀ ∧
    hessC (fun z => xiPot ((g (T z))ᴴ * G (T z) * g (T z)) (z i)) z₀ =
      hessC (fun z => xiPot (G (T z)) (mob (g (T z)) (z i))) z₀ := by
  have hT2 : ContDiffAt ℝ 2 T z₀ := (hT.contDiffAt (n := 2)).restrict_scalars ℝ
  have hco : ContDiffAt ℝ 2 (fun z : Fin D → ℂ => z i) z₀ := ((analyticAt_coord i z₀).contDiffAt (n := 2)).restrict_scalars ℝ
  have hm2 : ContDiffAt ℝ 2 (fun z => mob (g (T z)) (z i)) z₀ :=
    ((analyticAt_mob g hg hT i hd).contDiffAt (n := 2)).restrict_scalars ℝ
  have hpd0 : (G (T z₀)).PosDef := hG.self_of_nhds
  have hCT : ∀ p q, ContDiffAt ℝ 2 (fun z => G (T z) p q) z₀ := fun p q => (hC p q).comp z₀ hT2
  have h2 : ContDiffAt ℝ 2 (fun z => xiPot (G (T z)) (mob (g (T z)) (z i))) z₀ :=
    contDiffAt_xiPot (fun z => G (T z)) _ z₀ hpd0 hCT hm2
  have h1 : ContDiffAt ℝ 2 (fun z => xiPot ((g (T z))ᴴ * G (T z) * g (T z)) (z i)) z₀ := by
    refine contDiffAt_xiPot (fun z => (g (T z))ᴴ * G (T z) * g (T z)) _ z₀ (GlobalTheory.T.log_sine_mobius_transform _ _ hpd0 hu).1 ?_ hco
    intro p q
    exact (contDiffAt_frame_entry G g (T z₀) hC hg p q).comp z₀ hT2
  refine ⟨h1, h2, ?_⟩
  have hmd : mobD (g (T z₀)) (z₀ i) ≠ 0 := div_ne_zero hu.ne_zero (pow_ne_zero 2 hd)
  rw [← ReciprocityTheory.AnForm.A.hessC_add_log_norm _ _ z₀ h2 (analyticAt_mobD g hg hT i hd) hmd]
  apply ReciprocityTheory.AnForm.A.hessC_congr'
  have e1 : ∀ᶠ z in 𝓝 z₀, (G (T z)).PosDef := hT.continuousAt.eventually hG
  have e2 : ∀ᶠ z in 𝓝 z₀, (g (T z)).det ≠ 0 := (analyticAt_det g hg hT).continuousAt.eventually_ne hu.ne_zero
  have e3 : ∀ᶠ z in 𝓝 z₀, den (g (T z)) (z i) ≠ 0 := (analyticAt_den g hg hT i).continuousAt.eventually_ne hd
  filter_upwards [e1, e2, e3] with z h1 h2 h3
  exact xiPot_frame _ _ h1 (isUnit_iff_ne_zero.2 h2) _ h3
end GlobalTheory.CompanionTheory.Ar.PB.FibPt
