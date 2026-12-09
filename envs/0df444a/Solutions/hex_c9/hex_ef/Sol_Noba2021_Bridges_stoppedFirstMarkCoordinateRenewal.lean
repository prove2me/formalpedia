-- Prove2me | solution 1 for Noba2021.Bridges.stoppedFirstMarkCoordinateRenewal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:43:13.006379+00:00
-- url     : https://prove2.me/submissions/dad2dc23-b133-454f-96dc-838bac858cb3

import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e7.hex_6f.Thm_Noba2021_Bridges_rawStrictPassageClockStopping
import Theorems.hex_f5.hex_95.Thm_Noba2021_Bridges_rawFirstPositiveJumpClockStopping
import Theorems.hex_50.hex_61.Thm_Noba2021_Bridges_stoppedCompetingExitContinuation
import Theorems.hex_91.hex_a8.Thm_Noba2021_Bridges_stoppedFirstMarkPathValueSplit
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0 < q) (i : Bool)
    (p : ℝ → ℝ) (hp : Measurable p) (hpb : ∀ z,p z∈Icc (0:ℝ) 1)
    (he : p = if i then phiUp M q a else phiDown M q a) :
    ∃ G : (ℝ≥0 → ℝ) → WithTop ℝ≥0, Measurable G ∧
      (∀ y : ℝ≥0 → ℝ, IsCadlag y → y 0=0 →
        let Y (x : ℝ) := if x<0 then 0 else y x.toNNReal
        (G y : ℝ≥0∞)=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
          {s : ℝ | 0 < s ∧ Function.leftLim Y s < Y s})) ∧
      ∃ V : (ℝ≥0 → ℝ) → ℝ, Measurable V ∧
        p x=(∫ ω,V (fun t => M.X t ω) ∂P) ∧
        ∀ y : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt y (Ici t) t) →
          let u := firstAbove (fun t (_ : Unit) => x+y t) a ()
          let d := firstBelow (fun t (_ : Unit) => x+y t) 0 ()
          let τ := G y
          let K := if i then (if u < d then disc q u else 0)
                   else (if d < u then disc q d else 0)
          V y = (if min u d < τ then K else 0)+
            (if τ ≤ min u d then disc q τ else 0)*p (x+y (τ.untopD 0)) := by
  letI : F.IsRightContinuous := M.rightContinuous
  obtain ⟨G,hG,hGs,hGc⟩ := Noba2021.Bridges.rawFirstPositiveJumpClockStopping
  obtain ⟨U,hU,hUs,hUc⟩ := Noba2021.Bridges.rawStrictPassageClockStopping a
  obtain ⟨D,hD,hDs,hDc⟩ := Noba2021.Bridges.rawStrictPassageClockStopping 0
  obtain ⟨E,hE,hEc⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  let up (y : ℝ≥0 → ℝ) := U (fun t => x+y t)
  let dn (y : ℝ≥0 → ℝ) := D (fun t => -(x+y t))
  let C (y : ℝ≥0 → ℝ) : WithTop ℝ≥0 := G y
  let K (y : ℝ≥0 → ℝ) := match i with
    | true => if up y < dn y then disc q (up y) else 0
    | false => if dn y < up y then disc q (dn y) else 0
  let H (y : ℝ≥0 → ℝ) := if min (up y) (dn y) < C y then K y else 0
  let J (y : ℝ≥0 → ℝ) := if C y ≤ min (up y) (dn y) then disc q (C y) else 0
  let s (y : ℝ≥0 → ℝ) := (C y).untopD 0
  let Z (y : ℝ≥0 → ℝ) (t : ℝ≥0) := E (y,s y+t)
  let V (y : ℝ≥0 → ℝ) := H y+J y*p (x+E (y,s y))
  have hum : Measurable up := hU.comp (measurable_pi_lambda _ fun t =>
    measurable_const.add (measurable_pi_apply t))
  have hdm : Measurable dn := hD.comp (measurable_pi_lambda _ fun t =>
    (measurable_const.add (measurable_pi_apply t)).neg)
  have hcm : Measurable C := hG
  have sm : Measurable s := (WithTop.measurable_untopD _).comp hcm
  have zM : Measurable Z := measurable_pi_lambda _ (fun t =>
    hE.comp (measurable_id.prodMk (sm.add_const t)))
  have hdisc := (Noba2021.Bridges.discountContinuous q hq).measurable
  have hKm : Measurable K := by
    cases i
    · change Measurable (fun y => if dn y < up y then disc q (dn y) else 0)
      apply Measurable.ite (measurableSet_lt hdm hum) _ measurable_const
      exact hdisc.comp hdm
    · change Measurable (fun y => if up y < dn y then disc q (up y) else 0)
      apply Measurable.ite (measurableSet_lt hum hdm) _ measurable_const
      exact hdisc.comp hum
  have hHm : Measurable H := Measurable.ite (measurableSet_lt (hum.min hdm) hcm) hKm measurable_const
  have hJm : Measurable J := Measurable.ite (measurableSet_le hcm (hum.min hdm)) (hdisc.comp hcm) measurable_const
  have hVm : Measurable V := hHm.add (hJm.mul (hp.comp (measurable_const.add
    (hE.comp (measurable_id.prodMk sm)))))
  have hb (t : WithTop ℝ≥0) := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1 t
  have kB (y : ℝ≥0 → ℝ) : K y∈Icc (0:ℝ) 1 := by cases i <;> dsimp only [K] <;> split_ifs <;> first | exact hb _ | norm_num
  have jB (y : ℝ≥0 → ℝ) : J y∈Icc (0:ℝ) 1 := by unfold J; split_ifs <;> first | exact hb _ | norm_num
  have hB (y : ℝ≥0 → ℝ) : H y∈Icc (0:ℝ) 1 := by unfold H; split_ifs <;> first | exact kB _ | norm_num
  have hCl (y : ℝ≥0 → ℝ) (hR : ∀ t, ContinuousWithinAt y (Ici t) t) :
      up y=firstAbove (fun t (_ : Unit) => x+y t) a () ∧
      dn y=firstBelow (fun t (_ : Unit) => x+y t) 0 () := by
    have hr (t : ℝ≥0) : ContinuousWithinAt (fun t => x+y t) (Ici t) t :=
      continuousWithinAt_const.add (hR t)
    refine ⟨hUc _ hr,?_⟩
    unfold dn
    have he := hDc (fun t => -(x+y t)) (fun t => (hr t).neg)
    rw [he]
    simp only [firstAbove,firstBelow,neg_pos]
  let X (ω : Ω) (t : ℝ≥0) := M.X t ω
  have hXm : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  let τ (ω : Ω) := C (X ω)
  let σ (ω : Ω) := min (up (X ω)) (dn (X ω))
  have hτ : IsStoppingTime F τ := hGs F M.X M.adapted
  have hσ : IsStoppingTime F σ := by
    apply IsStoppingTime.min
    · exact hUs F (fun t ω => x+M.X t ω) (fun t => measurable_const.add (M.adapted t))
    · exact hDs F (fun t ω => -(x+M.X t ω)) (fun t => (measurable_const.add (M.adapted t)).neg)
  have ht := Noba2021.Bridges.stoppedCompetingExitContinuation M τ σ hτ hσ q a x hq
  have futureAE : (fun ω => J (X ω)*K (Z (X ω))) =ᵐ[P]
    (fun ω =>
      let y (t : ℝ≥0) := x+M.X ((τ ω).untopD 0+t) ω
      let u := firstAbove (fun t (_ : Unit) => y t) a ()
      let d := firstBelow (fun t (_ : Unit) => y t) 0 ()
      J (X ω)*(if i then (if u < d then disc q u else 0) else
        (if d < u then disc q d else 0))) := by
    filter_upwards [M.levy.cadlag_ae] with ω ho
    have hR (t : ℝ≥0) : ContinuousWithinAt (X ω) (Ici t) t := (ho t).1
    have hz : Z (X ω) = (fun t => M.X ((τ ω).untopD 0+t) ω) := by
      funext t
      exact hEc _ hR _
    have hzR (t : ℝ≥0) : ContinuousWithinAt (Z (X ω)) (Ici t) t := by
      rw [hz]
      exact ((ho ((τ ω).untopD 0+t)).1.comp
        (continuous_const.add continuous_id).continuousWithinAt
        (fun v hv => add_le_add_right (show t ≤ v from hv) _))
    dsimp only
    unfold K
    rw [(hCl _ hzR).1,(hCl _ hzR).2,hz]
    cases i <;> simp
  have hFuture : (∫ ω,J (X ω)*K (Z (X ω)) ∂P) =
      ∫ ω,J (X ω)*p (x+E (X ω,s (X ω))) ∂P := by
    rw [integral_congr_ae futureAE]
    have hP : (fun ω => J (X ω)*p (x+E (X ω,s (X ω)))) =ᵐ[P]
      (fun ω => J (X ω)*p (x+M.X ((τ ω).untopD 0) ω)) := by
      filter_upwards [M.levy.cadlag_ae] with ω ho
      rw [hEc _ (fun t => (ho t).1)]
    rw [integral_congr_ae hP]
    cases i
    · convert ht.2 using 1
      · apply integral_congr_ae
        exact Eventually.of_forall (fun ω => by simp [J,τ,σ,firstAbove,firstBelow] <;> congr 5 <;> apply Subsingleton.elim)
      · rw [he]; rfl
    · convert ht.1 using 1
      · apply integral_congr_ae
        exact Eventually.of_forall (fun ω => by simp [J,τ,σ,firstAbove,firstBelow] <;> congr 5 <;> apply Subsingleton.elim)
      · rw [he]; rfl
  refine ⟨C,hcm,hGc,V,hVm,?_,?_⟩
  · have hKp : p x=∫ ω,K (X ω) ∂P := by
      rw [he]
      cases i <;> simp only [if_true,Bool.false_eq_true,if_false,phiUp,phiDown] <;> apply integral_congr_ae <;>
      filter_upwards [M.levy.cadlag_ae] with ω ho <;>
      have h := hCl (X ω) (fun t => (ho t).1) <;>
      unfold K <;> rw [h.1,h.2] <;> simp [X,firstAbove,firstBelow] <;> congr 5 <;> apply Subsingleton.elim
    have hS : (fun ω => K (X ω)) =ᵐ[P] (fun ω => H (X ω)+J (X ω)*K (Z (X ω))) := by
      filter_upwards [M.levy.cadlag_ae] with ω ho
      have hR (t : ℝ≥0) : ContinuousWithinAt (X ω) (Ici t) t := (ho t).1
      have hz : Z (X ω) = (fun t => M.X ((τ ω).untopD 0+t) ω) :=
        funext (fun t => hEc _ hR _)
      have hzR (t : ℝ≥0) : ContinuousWithinAt (Z (X ω)) (Ici t) t := by
        rw [hz]
        exact ((ho ((τ ω).untopD 0+t)).1.comp
          (continuous_const.add continuous_id).continuousWithinAt
          (fun v hv => add_le_add_right (show t ≤ v from hv) _))
      have H' := Noba2021.Bridges.stoppedFirstMarkPathValueSplit (fun t => x+X ω t) q a
        (fun t => continuousWithinAt_const.add (hR t)) (τ ω) i
      unfold H J K
      rw [(hCl _ hR).1,(hCl _ hR).2,(hCl _ hzR).1,(hCl _ hzR).2,hz]
      cases i <;> simpa [τ,X] using H'
    have hI (f : (ℝ≥0 → ℝ) → ℝ) (hf : Measurable f) (hbf : ∀ y,f y∈Icc (0:ℝ) 1) :
        Integrable (fun ω => f (X ω)) P :=
      Integrable.of_bound (hf.comp hXm).aestronglyMeasurable 1 (Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hbf _).1]
        exact (hbf _).2))
    have hbMul (u v : ℝ) (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) : u*v∈Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hu.1 hv.1,mul_le_one₀ hu.2 hv.1 hv.2⟩
    have hIH : Integrable (fun ω => H (X ω)) P := hI H hHm hB
    have hIF : Integrable (fun ω => J (X ω)*K (Z (X ω))) P :=
      hI (fun y => J y*K (Z y)) (hJm.mul (hKm.comp zM)) (fun y => hbMul _ _ (jB y) (kB _))
    have hIV : Integrable (fun ω => J (X ω)*p (x+E (X ω,s (X ω)))) P :=
      hI (fun y => J y*p (x+E (y,s y)))
        (hJm.mul (hp.comp (measurable_const.add (hE.comp (measurable_id.prodMk sm)))))
        (fun y => hbMul _ _ (jB y) (hpb _))
    change p x=(∫ ω,V (X ω) ∂P)
    simp only [V]
    rw [hKp,integral_congr_ae hS,integral_add hIH hIF,hFuture,integral_add hIH hIV]
  · intro y hR
    dsimp only
    unfold V H J K s
    rw [(hCl y hR).1,(hCl y hR).2,hEc y hR]
    cases i <;> simp
