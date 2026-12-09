-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.reflectedRecordWeightFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:36:37.20182+00:00
-- url     : https://prove2.me/submissions/3b302167-251c-4db1-bac2-1a4942972242

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_56.hex_6c.Thm_Renaud2019_Parisian_Bridges_finiteRecordClockShift
import Theorems.hex_80.hex_7f.Thm_Renaud2019_Parisian_Bridges_barrierReserveGeometry
import Theorems.hex_ed.hex_89.Thm_Renaud2019_Parisian_Bridges_shiftedNegativeOccupation
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- At each attained record past the barrier, the realised discount to
the next record is the past discount times the reflected shifted reward. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q b x a h : ℝ) (hxb : x ≤ b) (ha : b-x ≤ a) (hh : 0 ≤ h)
    (G : (ℝ≥0 → ℝ) → ℝ≥0∞)
    (hG : ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (range (fun s : Icc (0 : ℝ≥0) t => f s.1))) →
      let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : h < f t), (t : ℝ≥0∞)
      G f = if T = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
          {s : ℝ | 0 < s ∧ s ≤ T.toReal ∧
            b+f s.toNNReal-(⨆ u : Icc (0 : ℝ≥0) s.toNNReal, f u.1) < 0}).toReal))) :
    let U := riskProcess L x (barrierStrategy L x b)
    let w (t : ℝ≥0) (ω : Ω) := ENNReal.ofReal
      (Real.exp (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
    ∀ ω : Ω,
      (if firstUp L 0 (a+h) ω < ⊤ then w (firstUp L 0 (a+h) ω).toNNReal ω else 0) =
      if firstUp L 0 a ω < ⊤ then w (firstUp L 0 a ω).toNNReal ω *
        G (fun u => L.X ((firstUp L 0 a ω).toNNReal+u) ω - L.X (firstUp L 0 a ω).toNNReal ω)
      else 0 := by
  dsimp only
  let U := riskProcess L x (barrierStrategy L x b)
  let w (t : ℝ≥0) (ω : Ω) := ENNReal.ofReal
    (Real.exp (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
  intro ω
  let T := firstUp L 0 a ω
  let S := firstUp L 0 (a+h) ω
  have ha0 : 0 ≤ a := (sub_nonneg.mpr hxb).trans ha
  have hm : T ≤ S := by
    simp only [T,S,firstUp,if_pos ha0,if_pos (ha0.trans (le_add_of_nonneg_right hh)),
      sub_zero,twoSidedExitUpTimeCorrected]
    exact le_iInf fun s => le_iInf fun hs =>
      iInf_le_of_le s (iInf_le_of_le ((le_add_of_nonneg_right hh).trans_lt hs) le_rfl)
  change (if S < ⊤ then w S.toNNReal ω else 0) =
      if T < ⊤ then w T.toNNReal ω * G (fun u => L.X (T.toNNReal+u) ω - L.X T.toNNReal ω) else 0
  by_cases hT : T < ⊤
  swap
  · have hS : ¬ S < ⊤ := fun hs => hT (hm.trans_lt hs)
    rw [if_neg hS,if_neg hT]
  let u := T.toNNReal
  let f (t : ℝ≥0) := L.X (u+t) ω-L.X u ω
  let R : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : h < f t), (t:ℝ≥0∞)
  have hu : (u:ℝ≥0∞) = T := ENNReal.coe_toNNReal hT.ne
  have hS : S = (u:ℝ≥0∞)+R := Bridges.finiteRecordClockShift L a h ha0 hh ω u hu
  have hfR (t : ℝ≥0) : ContinuousWithinAt f (Ici t) t := by
    have hc : Continuous (fun r : ℝ≥0 => u+r) := continuous_const.add continuous_id
    have hm' : MapsTo (fun r : ℝ≥0 => u+r) (Ici t) (Ici (u+t)) :=
      fun r hr => show u+t ≤ u+r from add_le_add_right (show t ≤ r from hr) u
    exact ((L.rightCont ω (u+t)).comp (f := fun r : ℝ≥0 => u+r) hc.continuousWithinAt hm').sub continuousWithinAt_const
  have hxB (t : ℝ≥0) : BddAbove (range (fun s : Icc (0:ℝ≥0) t => L.X (u+s.1) ω)) := by
    refine ⟨runningSup L (u+t) ω,?_⟩
    rintro y ⟨s,rfl⟩
    exact ((runningSup_monotone_and_path_le L ω).2 _).trans
      ((runningSup_monotone_and_path_le L ω).1 (add_le_add_right s.2.2 _))
  have hfB (t : ℝ≥0) : BddAbove (range (fun s : Icc (0:ℝ≥0) t => f s.1)) := by
    obtain ⟨k,hk⟩ := hxB t
    refine ⟨k-L.X u ω,?_⟩
    rintro y ⟨s,rfl⟩
    exact sub_le_sub_right (hk (mem_range_self s)) _
  have hfS (t : ℝ≥0) : (⨆ s : Icc (0:ℝ≥0) t, f s.1) =
      (⨆ s : Icc (0:ℝ≥0) t, L.X (u+s.1) ω)-L.X u ω := by
    letI : Nonempty (Icc (0:ℝ≥0) t) := ⟨⟨0,le_rfl,zero_le⟩⟩
    apply le_antisymm
    · exact ciSup_le fun s => sub_le_sub_right (le_ciSup (hxB t) s) _
    · apply sub_le_iff_le_add.mpr
      exact ciSup_le fun s => (sub_le_iff_le_add.mp (le_ciSup (hfB t) s))
  have hU (t : ℝ≥0) : U (u+t) ω =
      b+f t-(⨆ s : Icc (0:ℝ≥0) t, f s.1) := by
    change riskProcess L x (barrierStrategy L x b) (u+t) ω = _
    rw [hfS, (Bridges.barrierReserveGeometry L x b hxb).2.2 a ha ω u hu t]
    dsimp [f]
    ring
  rw [if_pos hT]
  change (if S < ⊤ then w S.toNNReal ω else 0) = w u ω * G f
  rw [hG f hfR hfB]
  change (if S < ⊤ then w S.toNNReal ω else 0) = w u ω * (if R = ⊤ then 0 else _)
  by_cases hR : R = ⊤
  · simp [hR,hS]
  · have hStop : S < ⊤ := lt_top_iff_ne_top.mpr (hS.trans_ne (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,hR⟩))
    have hNs : S.toNNReal = u+R.toNNReal := by
      rw [hS,ENNReal.toNNReal_add ENNReal.coe_ne_top hR,ENNReal.toNNReal_coe]
    let V (t : ℝ≥0) := U t ω
    have hV : Measurable V := (rightContinuous_measurable_sections_joint_evaluation U
      (fun t => ((Bridges.barrierReserveGeometry L x b hxb).1 t).mono (𝓕.le _) le_rfl)
      (Bridges.barrierReserveGeometry L x b hxb).2.1).comp (measurable_id.prodMk measurable_const)
    have hO := Bridges.shiftedNegativeOccupation V hV u R.toNNReal
    have hO' : (negativeOccupation U (u+R.toNNReal) ω).toReal -
        (negativeOccupation U u ω).toReal =
        (volume {s : ℝ | 0 < s ∧ s ≤ R.toReal ∧
          b+f s.toNNReal-(⨆ j : Icc (0:ℝ≥0) s.toNNReal, f j.1) < 0}).toReal := by
      simpa only [negativeOccupation,V,ENNReal.coe_toNNReal_eq_toReal,hU] using hO
    rw [if_pos hStop,if_neg hR,hNs]
    unfold w
    rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
    congr 2
    rw [←hO',NNReal.coe_add,ENNReal.coe_toNNReal_eq_toReal]
    rw [ENNReal.coe_toNNReal_eq_toReal]
    ring

