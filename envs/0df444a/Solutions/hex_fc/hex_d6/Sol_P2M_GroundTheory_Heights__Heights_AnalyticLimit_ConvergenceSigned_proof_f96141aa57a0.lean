-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_proof_f96141aa57a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:34:28.055985+00:00
-- url     : https://prove2.me/submissions/89d82ffd-304e-4d9a-b77a-5ecfaafaf737

import Mathlib
import Definitions.hex_f1.hex_f5.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Measure
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Theorems.hex_ea.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isFiniteMeasure_tvMeasure_641c2f050de1
import Theorems.hex_0e.hex_60.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_abs_mInt_le_5b459bb99dbe
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_5f.hex_1f.Thm_ReciprocityTheory_AnForm_M_integral_chartPartMeasure
import Theorems.hex_ce.hex_42.Thm_ReciprocityTheory_AnForm_M_isFiniteMeasure_chartPartMeasure
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable ChartPartition integralWith
  locDens chartPartMeasure integral_chartPartMeasure isFiniteMeasure_chartPartMeasure existsPartition
  locDensCont mIntegrableCont)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace ConvergenceSigned
theorem _root_.solution : ConvergenceSigned.Statement := by
  intro D X _ _ _ _ _ A Φ hΦ Yo r M CE hB f hf hfi a K ℓ ha hK hℓ hnear hfar
  have := isFiniteMeasure_tvMeasure A Φ hΦ
  obtain ⟨hfI, habs⟩ := abs_mInt_le A Φ hΦ f hf hfi
  set ind := (tail Yo r ℓ).indicator fun x => Real.log (r x) with hind
  have hindI : Integrable ind (tvMeasure A Φ) := hB.tailInt ℓ hℓ
  have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hind0 : ∀ x, 0 ≤ ind x := fun x => Set.indicator_nonneg
    (fun y hy => Real.log_nonneg (by linarith [hy.2])) x
  have hae : ∀ᵐ x ∂tvMeasure A Φ, x ∈ Yo := mem_ae_iff.2 hB.null
  have hpt : ∀ᵐ x ∂tvMeasure A Φ, |f x| ≤ a + K * ind x := by
    filter_upwards [hae] with x hx
    by_cases hr : r x ≤ ℓ
    · have := hnear x hx hr
      have := mul_nonneg hK (hind0 x)
      linarith
    · replace hr := not_le.1 hr
      have hxt : x ∈ tail Yo r ℓ := ⟨hx, hr.le⟩
      rw [hind, Set.indicator_of_mem hxt]
      have := hfar x hx hr
      linarith
  have hint : ∫ x, |f x| ∂tvMeasure A Φ ≤ ∫ x, (a + K * ind x) ∂tvMeasure A Φ :=
    integral_mono_ae hfI.abs ((integrable_const a).add (hindI.const_mul K)) hpt
  rw [integral_add (integrable_const a) (hindI.const_mul K), integral_const, integral_const_mul,
    smul_eq_mul] at hint
  have hmass : (tvMeasure A Φ).real univ ≤ M := by
    rw [Measure.real, ← measure_congr (ae_eq_univ.2 hB.null)]
    exact hB.mass
  have e1 : (tvMeasure A Φ).real univ * a ≤ M * a := mul_le_mul_of_nonneg_right hmass ha
  have e2 : K * ∫ x, ind x ∂tvMeasure A Φ ≤ K * (CE * Real.log ℓ ^ (D + 1) / ℓ) :=
    mul_le_mul_of_nonneg_left (hB.tailLog ℓ hℓ) hK
  linarith
end ConvergenceSigned
end GroundTheory.Heights₂.Heights.AnalyticLimit
