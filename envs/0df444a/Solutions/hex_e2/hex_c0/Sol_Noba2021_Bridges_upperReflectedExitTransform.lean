-- Prove2me | solution 1 for Noba2021.Bridges.upperReflectedExitTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:55:25.409752+00:00
-- url     : https://prove2.me/submissions/9a117ce1-4bf7-47ef-aae4-72df2c3e8d2c

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0e.hex_5a.Thm_Noba2021_Bridges_upperReflectedExitAtFirstContact
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_d4.hex_fa.Thm_Noba2021_Bridges_stoppedCompetingExitDiscountFactor
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_0e.hex_65.Thm_Noba2021_Bridges_discountAtSumOfTimes
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : x ∈ Icc 0 a) :
    (∫ ω, disc q (firstBelow (upper M a x) 0 ω) ∂P) =
      phiDown M q a x + phiUp M q a x * nu M q a := by
  let X (ω : Ω) (t : ℝ≥0) := M.X t ω
  let W (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  let U := firstAbove W a
  let D := firstBelow W 0
  let C (ω : Ω) := firstBelow (upper M a x) 0 ω
  let s (ω : Ω) : ℝ≥0 := (U ω).untopD 0
  let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
  obtain ⟨K,hKm,hK⟩ := Noba2021.Bridges.measurableReflectedExitFunctional 0 a le_rfl
  let G (p : ℝ≥0 → ℝ) := disc q (K p)
  let A (ω : Ω) := if U ω < D ω then disc q (U ω) else 0
  let B (ω : Ω) := if D ω < U ω then disc q (D ω) else 0
  have hU : IsStoppingTime F U :=
    Noba2021.Bridges.adaptedStrictPassageStopping M W a
      (fun t => measurable_const.add (M.adapted t))
      (M.levy.cadlag_ae.mono fun _ hw => fun t => continuousWithinAt_const.add (hw t).1)
  have hDe : D = firstAbove (fun t ω => -W t ω) 0 := by
    funext ω
    unfold D firstBelow firstAbove
    congr 1
    ext t
    simp only [mem_setOf_eq,neg_pos]
  have hD : IsStoppingTime F D := hDe.symm ▸
    Noba2021.Bridges.adaptedStrictPassageStopping M (fun t ω => -W t ω) 0
      (fun t => (measurable_const.add (M.adapted t)).neg)
      (M.levy.cadlag_ae.mono fun _ hw => fun t => (continuousWithinAt_const.add (hw t).1).neg)
  have hG : Measurable G := (Noba2021.Bridges.discountContinuous q hq).measurable.comp hKm
  have hN : (∫ ω, G (X ω) ∂P) = nu M q a := by
    unfold nu
    apply integral_congr_ae
    filter_upwards [M.levy.cadlag_ae] with ω ho
    change disc q (K (X ω)) = disc q (firstBelow (upper M a a) 0 ω)
    rw [hK _ ho (congrFun M.levy.start_zero ω)]
    congr 1
    unfold firstAbove firstBelow
    congr 1
    ext t
    simp only [mem_setOf_eq,upper,sub_self,Kyprianou.Ch03.reflectedSup,sub_neg,X]
  have hFactor := Noba2021.Bridges.stoppedCompetingExitDiscountFactor M U D hU hD q hq G hG
  have hV : AEMeasurable V P :=
    (Noba2021.Bridges.stoppedObservableFutureJoint M U hU (fun _ : Ω => (0:ℝ)) measurable_const).1
  have hA : Integrable A P := (Noba2021.Bridges.exitPayoffIntegrable M q a x hq.le).1
  have hB : Integrable B P := (Noba2021.Bridges.exitPayoffIntegrable M q a x hq.le).2
  have hQ := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
  have hI : Integrable (fun ω => A ω * G (V ω)) P := by
    refine (integrable_const (1:ℝ)).mono'
      (hA.aemeasurable.mul (hG.comp_aemeasurable hV)).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun ω => by
      have hA : 0 ≤ A ω ∧ A ω ≤ 1 := by unfold A; split_ifs; exacts [hQ _,⟨le_rfl,zero_le_one⟩]
      have hG : 0 ≤ G (V ω) ∧ G (V ω) ≤ 1 := hQ _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hA.1 hG.1)]
      exact mul_le_one₀ hA.2 hG.1 hG.2)
  have hEq : (fun ω => disc q (C ω)) =ᵐ[P] fun ω => B ω+A ω*G (V ω) := by
    filter_upwards [M.levy.cadlag_ae] with ω ho
    have H := Noba2021.Bridges.upperReflectedExitAtFirstContact (X ω) ho
      (congrFun M.levy.start_zero ω) a x ha hx
    dsimp only at H
    have hC : C ω = firstAbove (fun t (_ : Unit) =>
        max (a-x) (LevyExtrema.SBA.runSup (X ω) t)-X ω t) a () := by
      unfold C firstBelow firstAbove
      congr 1
      ext t
      simp only [mem_setOf_eq,upper,Kyprianou.Ch03.reflectedSup,sub_neg,X]
    obtain ⟨_,_,_,hc⟩ := Noba2021.Bridges.bandExitClassification (fun t => W t ω) a ha
      (by simpa only [W,M.levy.start_zero,add_zero] using hx)
      (fun t => continuousWithinAt_const.add (ho t).1)
    change disc q (C ω) = B ω+A ω*G (V ω)
    rcases hc with ⟨hu,hd⟩ | ⟨t,ht,hu⟩ | ⟨t,ht,hd⟩
    · change U ω = ⊤ at hu
      change D ω = ⊤ at hd
      have he : ¬ U ω < D ω := by rw [hu,hd]; exact lt_irrefl _
      rw [hC,H.1 he]
      change disc q (D ω) = _
      simp [A,B,hu,hd,disc]
    · change U ω = (t:WithTop ℝ≥0) at ht
      change U ω < D ω at hu
      have hh := H.2 t ht hu
      have ht' : s ω = t := by simp only [s,ht,WithTop.untopD_coe]
      have hV₀ : V ω 0 = 0 := by simp only [V,add_zero,sub_self]
      have hVp : IsCadlag (V ω) := by
        intro u
        have hadd : Continuous (fun v : ℝ≥0 => s ω+v) := continuous_const.add continuous_id
        refine ⟨?_,?_⟩
        · exact (((ho (s ω+u)).1).comp hadd.continuousWithinAt
            (fun v hv => show s ω+u ≤ s ω+v from add_le_add le_rfl hv)).sub continuousWithinAt_const
        · obtain ⟨b,hb⟩ := (ho (s ω+u)).2
          have H' : Tendsto (fun v : ℝ≥0 => s ω+v) (𝓝[<]u) (𝓝[<](s ω+u)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨hadd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
            filter_upwards [self_mem_nhdsWithin] with v hv
            exact show s ω+v < s ω+u from add_lt_add_right (show v < u from hv) (s ω)
          exact ⟨b-M.X (s ω) ω,(hb.comp H').sub tendsto_const_nhds⟩
      have hk := hK (V ω) hVp hV₀
      let Q (u : ℝ≥0) := X ω (t+u)-X ω t
      have hVeq : Q = V ω := by funext u; simp only [Q,V,ht',X]
      let E (p : ℝ≥0 → ℝ) : ℝ≥0∞ :=
        firstAbove (fun u (_ : Unit) => LevyExtrema.SBA.runSup p u-p u) a ()
      have hCQ : (C ω : ℝ≥0∞) = (t:ℝ≥0∞)+E Q := hC.trans hh
      rw [hVeq] at hCQ
      -- The shifted path starts at zero, so its running supremum is nonnegative.
      have hmax (u : ℝ≥0) : max 0 (LevyExtrema.SBA.runSup (V ω) u) =
          LevyExtrema.SBA.runSup (V ω) u :=
        max_eq_right (((Noba2021.Bridges.runningSupForCadlag (V ω) hVp hV₀).2.1 u).2)
      simp only [hmax] at hk
      have hEK : E (V ω) = K (V ω) := hk.symm
      rw [hEK] at hCQ
      let k : WithTop ℝ≥0 := K (V ω)
      have he : C ω = (t:WithTop ℝ≥0)+k := hCQ
      rw [he,Noba2021.Bridges.discountAtSumOfTimes]
      simp only [A,B,if_pos hu,if_neg hu.not_gt,zero_add,G,ht,k]
    · change D ω < U ω at hd
      rw [hC,H.1 hd.not_gt]
      change disc q (D ω) = _
      simp only [A,B,if_pos hd,if_neg hd.not_gt,zero_mul,add_zero]
  rw [integral_congr_ae hEq,integral_add hB hI,hFactor,hN]
  rfl
