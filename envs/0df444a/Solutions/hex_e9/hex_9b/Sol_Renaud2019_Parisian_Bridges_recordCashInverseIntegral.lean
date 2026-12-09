-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.recordCashInverseIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:22:21.533731+00:00
-- url     : https://prove2.me/submissions/b49af161-a986-4722-ad7d-53278c83eed1

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_bb.hex_0d.Thm_Renaud2019_Parisian_Bridges_continuousRecordInverseStieltjes
import Theorems.hex_a0.hex_1b.Thm_Renaud2019_Parisian_Bridges_recordClockJointMeasurable
import Theorems.hex_b6.hex_26.Thm_AvramDividend_Classical_avram_ws01e_b_runningSup_gt_iff_strict_upcrossing_before_horizon
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- From below the barrier, arbitrary nonnegative measurable cash weights
against the exact dividend measure can be integrated in level against the
original Lévy strict record clocks. This is pathwise and includes killed
forever levels and the absence of an initial atom. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x b : ℝ) (hxb : x ≤ b) (ω : Ω) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    let τ (y : ℝ) := firstUp L 0 (b-x+y) ω
    (∫⁻ s in Ici (0 : ℝ), w s ∂dividendMeasure (barrierStrategy L x b) ω) =
      ∫⁻ y in Ioi (0 : ℝ), if τ y < ⊤ then w (τ y).toReal else 0 := by
  let d (t : ℝ≥0) := barrierStrategy L x b t ω
  let τ (y : ℝ) := firstUp L 0 (b-x+y) ω
  let S := fun t => runningSup L t ω
  let A (y : ℝ) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : y < d t), (t : ℝ≥0∞)
  let B : Set ℝ := {y | 0 < y ∧ A y < ⊤}
  have hS0 : S 0 = 0 := by
    rw [show S 0 = (⨆ u : Icc (0:ℝ≥0) 0, L.X u.1 ω) from (runningSup_eq_rawSup_nonneg L 0 ω).1]
    have he (u : Icc (0:ℝ≥0) 0) : L.X u.1 ω = 0 := by
      rw [show (u.1 : ℝ≥0) = 0 from le_antisymm u.2.2 u.2.1,L.X_zero]
    simp_rw [he]
    simp
  have hD (t : ℝ≥0) : d t = max 0 (x-b + S t) := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [d,barrierStrategy,hS0,max_eq_left (sub_nonpos.mpr hxb)]
    · simp only [d,barrierStrategy,if_neg ht,S,(runningSup_eq_rawSup_nonneg L t ω).1]
  have hd0 : d 0 = 0 := by simp [d,barrierStrategy]
  have hmon : Monotone d := fun s t hst => by
    rw [hD s,hD t]
    exact max_le_max le_rfl (add_le_add_right ((runningSup_monotone_and_path_le L ω).1 hst) _)
  have hcont : Continuous d := by
    have H := (Bridges.recordClockJointMeasurable L).1 ω
    rw [show d = fun t => max 0 (x-b + S t) from funext hD]
    exact continuous_const.max (continuous_const.add H)
  have hEquip (y : ℝ) (hy : 0 < y) : A y = τ y := by
    have hl : 0 ≤ b-x+y := add_nonneg (sub_nonneg.mpr hxb) hy.le
    have hObs (t : ℝ≥0) : y < d t ↔ b-x+y < S t := by
      rw [hD,lt_max_iff]
      simp only [not_lt_of_ge hy.le,false_or]
      constructor <;> intro H <;> linarith
    apply le_antisymm
    · unfold τ firstUp
      rw [if_pos hl,sub_zero,twoSidedExitUpTimeCorrected]
      refine le_iInf fun t => le_iInf fun ht => ?_
      have hSt : b-x+y < S t := ht.trans_le ((runningSup_monotone_and_path_le L ω).2 t)
      exact iInf_le_of_le t (iInf_le_of_le ((hObs t).mpr hSt) le_rfl)
    · refine le_iInf fun t => le_iInf fun ht => ?_
      have hSt := (hObs t).mp ht
      have H := (avram_ws01e_b_runningSup_gt_iff_strict_upcrossing_before_horizon L (b-x+y) hl ω t).mp hSt
      simpa only [τ,firstUp,if_pos hl,sub_zero,twoSidedExitUpTimeCorrected] using H.le
  have hμ : dividendMeasure (barrierStrategy L x b) ω =
      (volume.restrict B).map (fun y => (A y).toReal) := by
    have hd : Monotone (fun s : ℝ => d s.toNNReal) := hmon.comp (fun _ _ h => Real.toNNReal_mono h)
    rw [dividendMeasure,dif_pos (show Monotone (fun s : ℝ => barrierStrategy L x b s.toNNReal ω) from hd)]
    exact Bridges.continuousRecordInverseStieltjes d hmon hcont hd0
  have hAM : Measurable A := by
    apply Monotone.measurable
    intro y z hyz
    exact le_iInf fun t => le_iInf fun hz => iInf_le_of_le t (iInf_le_of_le (hyz.trans_lt hz) le_rfl)
  have hB : MeasurableSet {y : ℝ | A y < ⊤} := measurableSet_lt hAM measurable_const
  change (∫⁻ s in Ici (0 : ℝ), w s ∂dividendMeasure (barrierStrategy L x b) ω) = _
  rw [hμ,←lintegral_indicator measurableSet_Ici,lintegral_map (hw.indicator measurableSet_Ici) hAM.ennreal_toReal]
  have hL : B = {y : ℝ | A y < ⊤} ∩ Ioi 0 := by ext y; simp [B,and_comm]
  rw [hL,←Measure.restrict_restrict hB,←lintegral_indicator hB]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy' : 0 < y := hy
  have hh : (A y).toReal ∈ Ici (0 : ℝ) := ENNReal.toReal_nonneg
  change ({v | A v < ⊤}.indicator (fun z => (Ici (0:ℝ)).indicator w (A z).toReal)) y =
    (if τ y < ⊤ then w (τ y).toReal else 0)
  rw [←hEquip y hy']
  by_cases h : A y < ⊤
  · rw [indicator_of_mem (show y ∈ {v | A v < ⊤} from h)]
    rw [indicator_of_mem hh,if_pos h]
  · rw [indicator_of_notMem (show y ∉ {v | A v < ⊤} from h),if_neg h]
