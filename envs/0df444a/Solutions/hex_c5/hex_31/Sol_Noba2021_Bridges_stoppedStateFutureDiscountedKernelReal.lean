-- Prove2me | solution 1 for Noba2021.Bridges.stoppedStateFutureDiscountedKernelReal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:41:38.704206+00:00
-- url     : https://prove2.me/submissions/e286eb02-3b2f-48a9-a4e3-04a006819edd

import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (U : Ω → ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (G : ℝ × (ℝ≥0 → ℝ) → ℝ) (hG : Measurable G) (hGB : ∀ p, |G p|≤1)
    (q : ℝ) (hq : 0<q) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
    let H (ω : Ω) := if τ ω≤σ ω then disc q (τ ω) else 0
    (∫ ω,H ω*G (U ω,V ω) ∂P) =
      ∫ ω,H ω*(∫ u,G (U ω,fun t => M.X t u) ∂P) ∂P := by
  let S := {ω | τ ω≠⊤}
  let m := P.restrict S
  let V (ω : Ω) (t : ℝ≥0) := M.X ((τ ω).untopD 0+t) ω-M.X ((τ ω).untopD 0) ω
  let H (ω : Ω) := if τ ω≤σ ω then disc q (τ ω) else 0
  let Z (ω : Ω) := (H ω,U ω)
  let W (ω : Ω) (t : ℝ≥0) := M.X t ω
  let K (z : (ℝ×ℝ) × (ℝ≥0 → ℝ)) := z.1.1 * G (z.1.2,z.2)
  have hc := (Noba2021.Bridges.discountContinuous q hq).measurable
  have hEvent : MeasurableSet[hτ.measurableSpace] {ω | τ ω≤σ ω} := by
    have hh := IsStoppingTime.measurableSet_stopping_time_le_min hτ hσ
    rw [IsStoppingTime.measurableSet_min_iff hτ hσ] at hh
    exact hh.1
  have hHm : Measurable[hτ.measurableSpace] H :=
    Measurable.ite hEvent (hc.comp hτ.measurable) measurable_const
  have hz : Measurable[hτ.measurableSpace] Z := hHm.prodMk hU
  have hZM : Measurable Z := hz.mono hτ.measurableSpace_le le_rfl
  have hW : Measurable W := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hK : Measurable K :=
    (measurable_fst.comp measurable_fst).mul
      (hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hHB (ω : Ω) : |H ω|≤1 := by
    unfold H
    split_ifs
    · have h := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1 (τ ω)
      simpa only [abs_of_nonneg h.1] using h.2
    · norm_num
  have hKS : Integrable K ((m.map Z).prod (P.map W)) := by
    have HZ : ∀ᵐ z ∂m.map Z, |z.1|≤1 :=
      (ae_map_iff hZM.aemeasurable (measurableSet_le (measurable_abs.comp measurable_fst) measurable_const)).mpr
        (Eventually.of_forall hHB)
    have hF : ∀ᵐ p ∂(m.map Z).prod (P.map W), |p.1.1|≤1 :=
      (Measure.ae_prod_iff_ae_ae
        (measurableSet_le (measurable_abs.comp (measurable_fst.comp measurable_fst)) measurable_const)).mpr
        (HZ.mono (fun _ hz => Eventually.of_forall (fun _ => hz)))
    refine Integrable.of_bound hK.aestronglyMeasurable 1 ?_
    filter_upwards [hF] with p hp
    rw [Real.norm_eq_abs,show K p=p.1.1*G (p.1.2,p.2) by rfl,abs_mul]
    exact mul_le_one₀ hp (abs_nonneg _) (hGB _)
  have ⟨hV,hLaw⟩ := Noba2021.Bridges.stoppedObservableFutureJoint M τ hτ Z hz
  have hJ : AEMeasurable (fun ω => (Z ω,V ω)) m :=
    hZM.aemeasurable.prodMk hV.restrict
  have hOuter : Measurable (fun z : ℝ×ℝ => ∫ p,K (z,p) ∂P.map W) :=
    hK.stronglyMeasurable.integral_prod_right'.measurable
  have hEq :
      (∫ ω,H ω*G (U ω,V ω) ∂m) =
        ∫ ω,H ω*(∫ u,G (U ω,W u) ∂P) ∂m := by
    change (∫ ω,K (Z ω,V ω) ∂m)=_
    rw [← integral_map hJ hK.aestronglyMeasurable,hLaw,integral_prod K hKS,
      integral_map hZM.aemeasurable hOuter.aestronglyMeasurable]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    have hK' : Measurable (fun p : (ℝ≥0 → ℝ) => K (Z ω,p)) :=
      hK.comp (measurable_const.prodMk measurable_id)
    change (∫ p,K (Z ω,p) ∂P.map W)=_
    rw [integral_map hW.aemeasurable hK'.aestronglyMeasurable]
    change (∫ u,H ω*G (U ω,W u) ∂P)=_
    exact integral_const_mul _ _
  have hZero (ω : Ω) (hω : ω∉S) : H ω=0 := by
    have htt : τ ω=⊤ := by by_contra ht; exact hω ht
    simp [H,htt,disc]
  change (∫ ω,H ω*G (U ω,V ω) ∂P) =
      ∫ ω,H ω*(∫ u,G (U ω,W u) ∂P) ∂P
  have hA : (∫ ω,H ω*G (U ω,V ω) ∂m) = ∫ ω,H ω*G (U ω,V ω) ∂P :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S) (fun ω hω => by rw [hZero ω hω,zero_mul])
  have hB : (∫ ω,H ω*(∫ u,G (U ω,W u) ∂P) ∂m) =
      ∫ ω,H ω*(∫ u,G (U ω,W u) ∂P) ∂P :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S) (fun ω hω => by rw [hZero ω hω,zero_mul])
  exact hA.symm.trans (hEq.trans hB)
