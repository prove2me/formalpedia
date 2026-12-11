-- Prove2me | solution 1 for Mata2024.Bridges.hresMeasurableAndBounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:59.397704+00:00
-- url     : https://prove2.me/submissions/801911fa-fda2-45ae-bf46-66b544b59044

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_33.hex_14.Thm_Mata2024_Bridges_rawUpperKilledOccupationJoint
import Theorems.hex_20.hex_cc.Thm_Mata2024_Bridges_boundedStoppedPathIntegral
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (α b C : ℝ) (hα : 0<α) (hb : 0≤b) (hC : 0≤C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ x∈Icc 0 b, ‖f x‖≤C) :
    let G := Hres M α b f
    Measurable G ∧ (∀ x, ‖G x‖≤C/α) ∧ (∀ x<0,G x=0) ∧ (∀ x≥b,G x=G b) := by
  classical
  let G := Hres M α b f
  let g := (Icc (0:ℝ) b).indicator f
  have hm : Measurable g := hf.indicator (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) b))
  have hg (x : ℝ) : ‖g x‖≤C := by
    by_cases h : x∈Icc (0:ℝ) b
    · simpa only [g,indicator_of_mem h] using hB x h
    · simpa only [g,indicator_of_notMem h,norm_zero] using hC
  obtain ⟨K,hmK,hK⟩ := Mata2024.Bridges.rawUpperKilledOccupationJoint α b hb g hm
  obtain ⟨V,hmV,hV⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  let J (x : ℝ) (ω : Ω) := K (x,fun t => M.X t ω)
  have hmJ : Measurable (Function.uncurry J) := hmK.comp
    (measurable_fst.prodMk ((measurable_pi_lambda _ fun t => (M.adapted t).mono (F.le t) le_rfl).comp measurable_snd))
  have Jm (x : ℝ) : Measurable (J x) := hmJ.comp (measurable_const.prodMk measurable_id)
  have ge (x : ℝ) : G x=∫ ω,J x ω ∂P := by
    apply integral_congr_ae
    filter_upwards [M.levy.cadlag_ae] with ω ho
    let p (t : ℝ≥0) := M.X t ω
    let Y (t : ℝ≥0) (_ : Unit) := upper M b x t ω
    let T : ℝ≥0∞ := strictBelow Y 0 ()
    have h0 := congrFun M.levy.start_zero ω
    have H := hK x p ho h0
    dsimp only at H
    change J x ω=∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T then
      Real.exp (-α*t)*g (Y t.toNNReal ()) else 0 at H
    rw [H]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    have ht : (t.toNNReal:WithTop ℝ≥0) < strictBelow (upper M b x) 0 ω ↔
        (t.toNNReal:ℝ≥0∞) < T := Iff.rfl
    by_cases h : (t.toNNReal:ℝ≥0∞)<T
    · have hY : Y t.toNNReal ()∈Icc 0 b := by
        refine ⟨?_,?_⟩
        · by_contra! hY
          exact (ht.mpr h).not_ge (sInf_le ⟨t.toNNReal,hY,rfl⟩)
        · have hs := (Noba2021.Bridges.runningSupForCadlag p ho h0).2.1 t.toNNReal
          dsimp [Y,upper,Kyprianou.Ch03.reflectedSup,p] at hs ⊢
          exact sub_le_self _ (sub_nonneg.mpr (hs.1.trans (le_max_right ..)))
      simp only [if_pos (ht.mpr h),if_pos h,g,indicator_of_mem hY]
      rfl
    · simp only [if_neg (ht.not.mpr h),if_neg h]
  have hJ (x : ℝ) : ∀ᵐ ω ∂P,‖J x ω‖≤C/α := by
    filter_upwards [M.levy.cadlag_ae] with ω ho
    let p (t : ℝ≥0) := M.X t ω
    let Y (t : ℝ≥0) (_ : Unit) := upper M b x t ω
    let T : ℝ≥0∞ := strictBelow Y 0 ()
    have h0 := congrFun M.levy.start_zero ω
    have HY (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s ()) (Ici t) t :=
      continuousWithinAt_const.sub ((continuousWithinAt_const.max
        ((Noba2021.Bridges.runningSupForCadlag p ho h0).2.2 t)).sub (ho t).1)
    have hYm : Measurable (fun t => Y t ()) := by
      have H := hmV.comp (measurable_const.prodMk measurable_id :
        Measurable (fun t : ℝ≥0 => ((fun s => Y s ()),t)))
      change Measurable (fun t : ℝ≥0 => V ((fun s => Y s ()),t)) at H
      rwa [show (fun t => V ((fun s => Y s ()),t))=(fun t => Y t ()) from funext (hV _ HY)] at H
    have H := hK x p ho h0
    dsimp only at H
    change J x ω=∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T then
      Real.exp (-α*t)*g (Y t.toNNReal ()) else 0 at H
    rw [H]
    exact (Mata2024.Bridges.boundedStoppedPathIntegral α C hα hC _ (hm.comp hYm)
      (fun t => hg (Y t ())) T).2
  change Measurable G ∧ (∀ x,‖G x‖≤C/α) ∧ (∀ x<0,G x=0) ∧ (∀ x≥b,G x=G b)
  refine ⟨by rw [show G=(fun x => ∫ ω,J x ω ∂P) from funext ge]
             exact hmJ.stronglyMeasurable.integral_prod_right'.measurable,?_,?_,?_⟩
  · intro x
    rw [ge]
    have h := norm_integral_le_of_norm_le (integrable_const (C/α)) (hJ x)
    simpa only [integral_const,probReal_univ,one_smul] using h
  · intro x hx
    apply integral_eq_zero_of_ae
    filter_upwards [M.levy.cadlag_ae] with ω ho
    let p (t : ℝ≥0) := M.X t ω
    have h0 := congrFun M.levy.start_zero ω
    have hY : upper M b x 0 ω=x := by
      simp only [upper,Kyprianou.Ch03.reflectedSup,LevyExtrema.SBA.runSup,Icc_self,image_singleton,
        csSup_singleton,h0,sub_zero,max_eq_left (show 0≤b-x by linarith)]
      ring
    have hz : strictBelow (upper M b x) 0 ω=0 :=
      le_antisymm (sInf_le ⟨0,hY.symm ▸ hx,rfl⟩) bot_le
    rw [hz]
    have Ho : (fun t : ℝ => if (t.toNNReal:WithTop ℝ≥0)<0 then
          Real.exp (-α*t)*f (upper M b x t.toNNReal ω) else 0) = fun _ => 0 := by
      funext t
      exact if_neg (not_lt_of_ge (show (0:WithTop ℝ≥0)≤(t.toNNReal:WithTop ℝ≥0) from bot_le))
    rw [Ho,integral_zero]
    rfl
  · intro x hx
    apply integral_congr_ae
    filter_upwards [M.levy.cadlag_ae] with ω ho
    let p (t : ℝ≥0) := M.X t ω
    have h0 := congrFun M.levy.start_zero ω
    have eq : (fun t (_ : Unit) => upper M b x t ω)=(fun t _ => upper M b b t ω) := by
      funext t _
      have hS := (Noba2021.Bridges.runningSupForCadlag p ho h0).2.1 t
      simp only [upper,Kyprianou.Ch03.reflectedSup,sub_self,max_eq_right hS.2,
        max_eq_right ((sub_nonpos.mpr hx).trans hS.2),p]
    have ht : strictBelow (upper M b x) 0 ω=strictBelow (upper M b b) 0 ω := by
      unfold strictBelow
      congr 1
      ext t
      simp only [congrFun (congrFun eq _) ()]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    dsimp only
    rw [ht,congrFun (congrFun eq _) ()]
