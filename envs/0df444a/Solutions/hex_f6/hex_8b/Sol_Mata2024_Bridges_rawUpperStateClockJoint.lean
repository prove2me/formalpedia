-- Prove2me | solution 1 for Mata2024.Bridges.rawUpperStateClockJoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:48:32.590889+00:00
-- url     : https://prove2.me/submissions/2d3546e7-a911-42e7-88e9-f5b1f0eaddbf

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_8a.hex_ef.Thm_Mata2024_Bridges_rawMeasurableDrawdownEvaluation
import Theorems.hex_32.hex_08.Thm_Mata2024_Bridges_rawStrictBelowIgnoresTimeZero
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (b : ℝ) (hb : 0≤b) :
    ∃ (Z : (ℝ×(ℝ≥0→ℝ))×ℝ≥0→ℝ) (T : ℝ×(ℝ≥0→ℝ)→ℝ≥0∞), Measurable Z ∧ Measurable T ∧
      ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        (∀ t,Z ((x,p),t)=Y t ()) ∧ T (x,p)=(strictBelow Y 0 ():ℝ≥0∞) := by
  classical
  obtain ⟨D,hmD,hD⟩ := Mata2024.Bridges.rawMeasurableDrawdownEvaluation
  obtain ⟨V,hmV,hV⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  let Z (z : (ℝ×(ℝ≥0→ℝ))×ℝ≥0) := min (z.1.1 + V (z.1.2,z.2)) (b-D (z.1.2,z.2))
  have hmZ : Measurable Z :=
    ((measurable_fst.comp measurable_fst).add
      (hmV.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).min
      (measurable_const.sub (hmD.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  let T (u : ℝ×(ℝ≥0→ℝ)) : ℝ≥0∞ :=
    if u.1<0 then 0 else ⨅ r : ℚ, if 0 < Real.toNNReal (r:ℝ) ∧ Z (u,Real.toNNReal (r:ℝ))<0
      then (Real.toNNReal (r:ℝ):ℝ≥0∞) else ⊤
  have hmT : Measurable T := Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    measurable_const (Measurable.iInf fun r => Measurable.ite
      ((MeasurableSet.const _).inter (measurableSet_lt
        (hmZ.comp (measurable_id.prodMk measurable_const)) measurable_const))
      measurable_const measurable_const)
  refine ⟨Z,T,hmZ,hmT,?_⟩
  intro x p hP h0
  let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
  have he (t : ℝ≥0) : Z ((x,p),t)=Y t () := by
    dsimp [Z,Y]
    rw [hD p hP h0,hV p (fun v => (hP v).1)]
    by_cases h : LevyExtrema.SBA.runSup p t≤b-x
    · rw [max_eq_left h,min_eq_left (by linarith)]
      ring
    · have h' := (le_of_not_ge h)
      rw [max_eq_right h',min_eq_right (by linarith)]
  have hYr (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s ()) (Ici t) t :=
    continuousWithinAt_const.sub ((continuousWithinAt_const.max
      ((Noba2021.Bridges.runningSupForCadlag p hP h0).2.2 t)).sub (hP t).1)
  have h0Y : Y 0 ()=min x b := by
    dsimp [Y]
    simp only [LevyExtrema.SBA.runSup,Icc_self,image_singleton,csSup_singleton,h0,sub_zero]
    by_cases h : x≤b
    · rw [max_eq_left (sub_nonneg.mpr h),min_eq_left h]; ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),min_eq_right (le_of_not_ge h),sub_zero]
  have hT : T (x,p)=(strictBelow Y 0 () : ℝ≥0∞) := by
    by_cases hx : x<0
    · have hk : strictBelow Y 0 ()=0 := by
        apply le_antisymm ?_ bot_le
        exact sInf_le ⟨0,by rw [h0Y]; exact (min_le_left x b).trans_lt hx,rfl⟩
      simp [T,hk,hx] <;> rfl
    · have hy : 0 ≤ Y 0 () := by rw [h0Y]; exact le_min (le_of_not_gt hx) hb
      have hK := Mata2024.Bridges.rawStrictBelowIgnoresTimeZero Y () 0 0 (by simpa only [zero_add] using hy)
      have hStrict : strictBelow Y 0 ()=Mata2024.firstBelow Y 0 () := by simpa only [zero_add] using hK
      rw [hStrict]
      change T (x,p)=(Noba2021.firstBelow Y 0 () : ℝ≥0∞)
      simp only [T,if_neg hx,he]
      apply eq_of_forall_gt_iff
      intro a
      rw [iInf_lt_iff]
      have hNeg (t : ℝ≥0) : ContinuousWithinAt (fun s => -Y s ()) (Ici t) t := (hYr t).neg
      have H := Noba2021.Bridges.rationalStrictCrossing (fun t => -Y t ()) 0 (a:WithTop ℝ≥0) hNeg
      have hh : Noba2021.firstAbove (fun t (_ : Unit) => -Y t ()) 0 ()=Noba2021.firstBelow Y 0 () := by
        unfold Noba2021.firstAbove Noba2021.firstBelow
        simp only [neg_pos]
      rw [hh] at H
      refine Iff.trans ?_ H.symm
      constructor
      · rintro ⟨r,hr⟩
        split_ifs at hr with h
        · exact ⟨r,h.1,hr,neg_pos.mpr h.2⟩
        · exact (not_lt_of_ge le_top hr).elim
      · rintro ⟨r,hr,ha,hY⟩
        exact ⟨r,by rwa [if_pos ⟨hr,neg_pos.mp hY⟩]⟩
  exact ⟨he,hT⟩
