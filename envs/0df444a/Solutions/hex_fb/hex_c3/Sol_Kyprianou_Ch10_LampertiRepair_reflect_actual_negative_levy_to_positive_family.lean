-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reflect_actual_negative_levy_to_positive_family
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:18:54.84948+00:00
-- url     : https://prove2.me/submissions/15df20ed-95b3-483b-9ebe-aea35c35fc36

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Theorems.hex_2a.hex_0c.Thm_Kyprianou_Ch10_LampertiRepair_actual_zero_start_driver_lift_to_all_starts

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (D : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (T : Mechanism.Parameters)
    (hψ : ∀ q : Time, D.ψ (q : ℝ) = Mechanism.psi T q + (T.killing : ℝ)) :
    ∃ Z : Levy.PositiveJumpPaths (ℝ × Ω),
      (∀ x, Z.law x = (Measure.dirac x).prod P) ∧
      (∀ t p, Z.path t p = p.1 - D.X t p.2) ∧ Levy.HasLevyLaw Z ∧
      (∀ t q : Time,
        (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * Z.path t w))) ∂Z.law 0) =
          ENNReal.ofReal (Real.exp ((t : ℝ) * (Mechanism.psi T q + (T.killing : ℝ))))) ∧
      ∀ x : ℝ, (¬ ∀ᵐ p ∂Z.law x, Monotone (fun t => Z.path t p)) →
        ¬ ∀ᵐ w ∂P, Antitone (fun t => D.X t w) := by
  classical
  letI := D.isProbability
  let X (t : Time) (w : Ω) := -D.X t w
  let lf (t : Time) (w : Ω) : ℝ := if h : 0 < t then -(D.leftLim w t h).choose else 0
  have hDM (t : Time) : Measurable (D.X t) := (D.adapted t).mono (F.le t) le_rfl
  have hX (t : Time) : Measurable (X t) := (hDM t).neg
  have hInit : ∀ᵐ w ∂P, X 0 w = 0 := Eventually.of_forall fun w => by simp [X,D.X_zero]
  have hRC (w : Ω) (t : Time) : ContinuousWithinAt (fun s => X s w) (Ici t) t := (D.rightCont w t).neg
  have hL (w : Ω) (t : Time) (ht : 0 < t) :
      Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (lf t w)) := by
    simpa only [lf,dif_pos ht] using (D.leftLim w t ht).choose_spec.neg
  have hJ (w : Ω) (t : Time) (ht : 0 < t) : lf t w ≤ X t w := by
    have H := D.noPosJumps w t (D.leftLim w t ht).choose ht (D.leftLim w t ht).choose_spec
    simpa only [lf,dif_pos ht] using neg_le_neg H
  have hInc (s t : Time) : P.map (fun w => X (s+t) w - X s w) = P.map (X t) := by
    have H := ((D.stationaryIncrements s (s+t) le_self_add).comp measurable_neg).map_eq
    have E (w : Ω) : -(D.X (s+t) w - D.X s w) = X (s+t) w - X s w := by
      dsimp [X]; ring
    change P.map ((fun z : ℝ => -z) ∘ (fun w => D.X (s+t) w-D.X s w)) =
      P.map ((fun z : ℝ => -z) ∘ D.X (s+t-s)) at H
    simpa only [Function.comp_def,E,add_tsub_cancel_left,X] using H
  have hInd (s t : Time) : IndepFun (fun w (r : {r : Time // r ≤ s}) => X r.1 w)
      (fun w => X (s+t) w - X s w) P := by
    let obs (w : Ω) (r : {r : Time // r ≤ s}) := X r.1 w
    have hObs : Measurable[F s] obs := by
      exact @measurable_pi_lambda Ω _ (fun _ => ℝ) (F s) _ obs
        (fun r => ((D.adapted r.1).neg).mono (F.mono r.2) le_rfl)
    have h := indep_of_indep_of_le_right (D.indepIncrements s (s+t) le_self_add) hObs.comap_le
    have H : IndepFun obs (fun w => D.X (s+t) w - D.X s w) P := h.symm
    have E (w : Ω) : -(D.X (s+t) w - D.X s w) = X (s+t) w - X s w := by
      dsimp [X]; ring
    simpa only [Function.comp_def,E,id_eq] using H.comp measurable_id measurable_neg
  obtain ⟨Z,hZL,hZP,hZ,hMap,hMono⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_zero_start_driver_lift_to_all_starts P X lf hX hInit hRC hL hJ hInc hInd
  refine ⟨Z,hZL,fun t p => by simp [hZP,X,sub_eq_add_neg],hZ,?_,?_⟩
  · intro t q
    let f (z : ℝ) := ENNReal.ofReal (Real.exp (-((q : ℝ) * z)))
    have hf : Measurable f :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul measurable_id).neg))
    rw [show (fun w => ENNReal.ofReal (Real.exp (-((q : ℝ) * Z.path t w)))) = f ∘ Z.path t from rfl,
      show (∫⁻ w, (f ∘ Z.path t) w ∂Z.law 0) = ∫⁻ y, f y ∂(Z.law 0).map (Z.path t)
        from (lintegral_map hf (Z.coordinate_measurable t)).symm,
      hMap,lintegral_map hf (hX t)]
    have H := D.laplace t (q : ℝ) q.coe_nonneg
    have h := ofReal_integral_eq_lintegral_ofReal H.1 (Eventually.of_forall fun _ => Real.exp_nonneg _)
    change (∫⁻ w, f (X t w) ∂P) = _
    simp only [f,X,mul_neg,neg_neg]
    rw [← h,H.2,show AvramDividend.Classical.laplaceExponent D.c D.σ D.ν (q : ℝ) = _ from hψ q]
  · intro x hn hm
    apply hn
    refine hMono x ?_
    filter_upwards [hm] with w hw
    intro a b hab
    exact neg_le_neg (hw hab)
