-- Prove2me | solution 1 for regularInverseClockRegenerativeScalarVersionsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:39:05.89533+00:00
-- url     : https://prove2.me/submissions/fa05d946-4a02-4812-b9f2-789f23f17a6f

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal ENNReal
set_option autoImplicit false

private theorem earlierStopTimeMeasurableAtLaterStop
    {Ω : Type} (F : NNReal → MeasurableSpace Ω) (hF : Monotone F)
    (R T : Ω → WithTop NNReal) (hR : IsStopTime F R) (hT : IsStopTime F T)
    (hRT : ∀ w, R w ≤ T w) :
    @Measurable Ω (WithTop NNReal) (InformationAtStop F T) inferInstance R := by
  letI : MeasurableSpace Ω := InformationAtStop F T
  apply measurable_of_Iic
  intro q
  rcases eq_or_ne q ⊤ with hq | hq
  · simp [hq]
  · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hq
    subst q
    apply MeasurableSpace.measurableSet_generateFrom
    intro t
    by_cases h : r ≤ t
    · exact (hF h _ (hR r)).inter (hT t)
    · have he : R ⁻¹' Iic (r : WithTop NNReal) ∩ {w | T w ≤ (t : WithTop NNReal)} =
          {w | T w ≤ (t : WithTop NNReal)} := by
        apply inter_eq_right.mpr
        intro w hw
        exact (hRT w).trans (hw.trans (WithTop.coe_le_coe.mpr (le_of_not_ge h)))
      rw [he]
      exact hT t

private theorem continuousAdmissibleClockFullScalarPastRegenerationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s : NNReal) (A : Set ({r : NNReal // r ≤ s} → WithTop NNReal))
    (hA : MeasurableSet A) (q : Nat → NNReal) (B : Set (Nat → WithTop NNReal))
    (hB : MeasurableSet B) :
    let τ (s : NNReal) (w : Ω) := inverseLocalTime L s w
    let R (s : NNReal) (w : Ω) := (τ s w).untopD 0
    P {w | τ s w ≠ ⊤ ∧ (fun r : {r : NNReal // r ≤ s} => τ r w) ∈ A ∧
      (fun n => if τ (s+q n) w = ⊤ then ⊤ else (↑(R (s+q n) w - R s w): WithTop NNReal)) ∈ B} =
      P {w | τ s w ≠ ⊤ ∧ (fun r : {r : NNReal // r ≤ s} => τ r w) ∈ A} *
        P {w | (fun n => τ (q n) w) ∈ B} := by
  dsimp only
  obtain ⟨T,hT,hAE,hReg⟩ :=
    Kyprianou.Ch06.WorkerC.continuousInverseSequenceRegenerationWithoutCompleteness P F X L
      hX hL hCont s
  obtain ⟨G,_,hG,hGe⟩ := Kyprianou.Ch06.WorkerC.inverseClockStopVersionWithoutCompleteness
    F hL.1 hL.2.1 L hL.2.2.1
  let V (r : {r : NNReal // r ≤ s}) (w : Ω) := min (G (r,w)) (T w)
  have hVstop (r : {r : NNReal // r ≤ s}) : IsStopTime F (V r) := by
    intro t
    have he : {w | V r w ≤ (t : WithTop NNReal)} =
        {w | G (r,w) ≤ (t : WithTop NNReal)} ∪ {w | T w ≤ (t : WithTop NNReal)} := by
      ext w; simp only [V,mem_setOf_eq,mem_union,min_le_iff]
    rw [he]
    exact (hG r t).union (hT t)
  let D : Set Ω := {w | (fun r => V r w) ∈ A}
  have hD : @MeasurableSet Ω (InformationAtStop F T) D := by
    letI : MeasurableSpace Ω := InformationAtStop F T
    apply (measurable_pi_lambda _ _ : Measurable (fun w => fun r => V r w)) hA
    intro r
    exact earlierStopTimeMeasurableAtLaterStop F hL.1.1 (V r) T (hVstop r) hT
      (fun w => min_le_right _ _)
  have he1 : ∀ᵐ w ∂P, w ∈ D ↔ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A := by
    filter_upwards [hAE,hL.2.2.2.1] with w hw hl
    change (fun r => V r w) ∈ A ↔ _
    have hei (r : {r : NNReal // r ≤ s}) : inverseLocalTime L r w ≤ inverseLocalTime L s w := by
      unfold inverseLocalTime
      apply sInf_le_sInf
      apply image_mono
      intro u hu
      exact r.property.trans_lt hu
    have hV : (fun r => V r w) = (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) := by
      funext r
      rw [show V r w = min (G (r,w)) (T w) from rfl,hGe w hl.2.1 r,hw,min_eq_left (hei r)]
    rw [hV]
  have hMeasure1 : P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A} := by
    apply measure_congr
    filter_upwards [he1] with w hw
    apply propext
    change (_ ∧ w ∈ D) ↔ (_ ∧ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A)
    rw [hw]
  rw [← hMeasure1, ← hReg D hD q B hB]
  apply measure_congr
  filter_upwards [he1] with w hw
  apply propext
  change (_ ∧ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A ∧ _) ↔ (_ ∧ w ∈ D ∧ _)
  rw [hw]

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    ∃ (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
      (R : NNReal → Set Ω),
      Monotone G ∧ (∀ t, G t ≤ m) ∧
      (∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t)) ∧
      (∀ t, @MeasurableSet Ω (G t) (R t)) ∧
      Antitone R ∧
      (∀ᵐ w ∂P, ∀ t, Z t w = ((inverseLocalTime L t w).untopD 0,0) ∧
        (w ∈ R t ↔ inverseLocalTime L t w ≠ ⊤)) ∧
      (∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D → ∀ B : Set (NNReal × NNReal),
        MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) := by
  classical
  obtain ⟨U,hU,_,hUe⟩ := Kyprianou.Ch06.WorkerC.inverseClockStopVersionWithoutCompleteness
    F hL.1 hL.2.1 L hL.2.2.1
  let Bad : Set Ω := {w | ¬ Monotone (fun t => L t w)}
  have hBad : P Bad = 0 := ae_iff.mp (hL.2.2.2.1.mono (fun _ hw => hw.2.1))
  let A₀ := (toMeasurable P Bad)ᶜ
  have hA₀ : MeasurableSet A₀ := (measurableSet_toMeasurable P Bad).compl
  have hGood : ∀ w ∈ A₀, Monotone (fun t => L t w) := by
    intro w hw
    by_contra hc
    exact hw (subset_toMeasurable P Bad hc)
  have hae : ∀ᵐ w ∂P, w ∈ A₀ := by
    apply ae_iff.mpr
    simpa [A₀,measure_toMeasurable] using hBad
  let W (t : NNReal) (w : Ω) := if w ∈ A₀ then U (t,w) else (⊤ : WithTop NNReal)
  have hW (t : NNReal) : Measurable (W t) :=
    (hU.comp (measurable_const.prodMk measurable_id)).ite hA₀ measurable_const
  let E (t : NNReal) (w : Ω) (r : {r : NNReal // r ≤ t}) := W r w
  let G (t : NNReal) := MeasurableSpace.comap (E t) inferInstance
  have hE (t : NNReal) : Measurable (E t) := measurable_pi_lambda _ (fun r => hW r)
  have hEG (t : NNReal) : @Measurable Ω _ (G t) inferInstance (E t) :=
    Measurable.of_comap_le le_rfl
  have hGG : Monotone G := by
    intro a b hab
    have hAB : @Measurable Ω _ (G b) inferInstance (E a) := by
      letI : MeasurableSpace Ω := G b
      change Measurable (E a)
      apply measurable_pi_lambda
      intro r
      exact (measurable_pi_apply (⟨r,r.property.trans hab⟩ : {t : NNReal // t ≤ b})).comp (hEG b)
    exact hAB.comap_le
  let Z (t : NNReal) (w : Ω) := ((W t w).untopD 0, (0:NNReal))
  let R (t : NNReal) := {w | W t w ≠ ⊤}
  have hWG (t : NNReal) : @Measurable Ω _ (G t) inferInstance (W t) :=
    (measurable_pi_apply (⟨t, le_rfl⟩ : {s : NNReal // s ≤ t})).comp (hEG t)
  have hZ (t : NNReal) : @Measurable Ω _ (G t) inferInstance (Z t) :=
    ((WithTop.measurable_untopD 0).comp (hWG t)).prodMk measurable_const
  have hRm (t : NNReal) : @MeasurableSet Ω (G t) (R t) :=
    ((hWG t) (measurableSet_singleton ⊤)).compl
  have hWa : ∀ᵐ w ∂P, ∀ t, W t w = inverseLocalTime L t w := by
    filter_upwards [hae] with w hw
    intro t
    simp only [W,if_pos hw,hUe w (hGood w hw)]
  have hRanti : Antitone R := by
    intro s t hst w hwt
    change W s w ≠ ⊤
    have hmono : W s w ≤ W t w := by
      by_cases hw : w ∈ A₀
      · simp only [W,if_pos hw,hUe w (hGood w hw)]
        unfold inverseLocalTime
        apply sInf_le_sInf
        exact image_mono (fun _ hc => hst.trans_lt hc)
      · simp only [W,if_neg hw,le_refl]
    exact ne_top_of_le_ne_top hwt hmono
  refine ⟨G,Z,R,hGG,(fun t => (hE t).comap_le),hZ,hRm,hRanti,
    hWa.mono (fun w hw r => ?_),?_⟩
  · simp [Z,R,hw]
  intro s t D hD B hB
  obtain ⟨A,hA,hAe⟩ := MeasurableSpace.measurableSet_comap.mp hD
  let C : Set (Nat → WithTop NNReal) :=
    {x | x 0 ≠ ⊤ ∧ ((x 0).untopD 0, (0:NNReal)) ∈ B}
  have hC : MeasurableSet C := by
    have hv : Measurable (fun x : Nat → WithTop NNReal => x 0) := measurable_pi_apply 0
    have hm : Measurable (fun x : Nat → WithTop NNReal => ((x 0).untopD 0, (0:NNReal))) :=
      ((WithTop.measurable_untopD 0).comp hv).prodMk measurable_const
    exact (hv (measurableSet_singleton (⊤ : WithTop NNReal))).compl.inter (hm hB)
  have hreg := continuousAdmissibleClockFullScalarPastRegenerationV1 P F X L hX hL hCont
    s A hA (fun _ => t) C hC
  dsimp only at hreg
  have hPrefix (w : Ω) (hw : ∀ r, W r w = inverseLocalTime L r w) :
      w ∈ D ↔ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A := by
    rw [← hAe]
    change E s w ∈ A ↔ _
    simp only [E,hw]
  have h1 : P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A ∧
        (fun n : Nat => if inverseLocalTime L (s+t) w = ⊤ then ⊤
          else (↑((inverseLocalTime L (s+t) w).untopD 0 -
            (inverseLocalTime L s w).untopD 0) : WithTop NNReal)) ∈ C} := by
    apply measure_congr
    filter_upwards [hWa] with w hw
    have hMon : inverseLocalTime L s w ≤ inverseLocalTime L (s+t) w := by
      unfold inverseLocalTime
      apply sInf_le_sInf
      exact image_mono (fun _ h => (le_self_add : s ≤ s+t).trans_lt h)
    apply propext
    change ((w ∈ D ∧ W (s+t) w ≠ ⊤) ∧ Z (s+t) w - Z s w ∈ B) ↔
      (inverseLocalTime L s w ≠ ⊤ ∧
        (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A ∧
        (fun _ : Nat => if inverseLocalTime L (s+t) w = ⊤ then ⊤
          else (↑((inverseLocalTime L (s+t) w).untopD 0 -
            (inverseLocalTime L s w).untopD 0) : WithTop NNReal)) ∈ C)
    by_cases ht : inverseLocalTime L (s+t) w = ⊤
    · simp [Z,hw,ht,C]
    · have hs := ne_top_of_le_ne_top ht hMon
      let d := (inverseLocalTime L (s+t) w).untopD 0 - (inverseLocalTime L s w).untopD 0
      have hCt : (fun _ : Nat => if inverseLocalTime L (s+t) w = ⊤ then ⊤
          else (↑d : WithTop NNReal)) ∈ C ↔ (d,(0:NNReal)) ∈ B := by
        rw [if_neg ht]
        change ((↑d : WithTop NNReal) ≠ ⊤ ∧ ((↑d : WithTop NNReal).untopD 0,0) ∈ B) ↔ _
        simpa only [WithTop.untopD_coe] using (and_iff_right (WithTop.coe_ne_top : (↑d : WithTop NNReal) ≠ ⊤))
      rw [hCt]
      simp only [Z,hw,ht,hs,hPrefix w hw,Prod.mk_sub_mk,tsub_zero,and_true,true_and]
      change ((_ ∧ inverseLocalTime L (s+t) w ≠ ⊤) ∧ (d,(0:NNReal)) ∈ B) ↔ _
      tauto
  have h2 : P (D ∩ R s) = P {w | inverseLocalTime L s w ≠ ⊤ ∧
      (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A} := by
    apply measure_congr
    filter_upwards [hWa] with w hw
    apply propext
    change (w ∈ D ∧ W s w ≠ ⊤) ↔ (inverseLocalTime L s w ≠ ⊤ ∧
      (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A)
    rw [hw,hPrefix w hw,and_comm]
  have h3 : P (R t ∩ Z t ⁻¹' B) = P {w | (fun _ : Nat => inverseLocalTime L t w) ∈ C} := by
    apply measure_congr
    filter_upwards [hWa] with w hw
    apply propext
    change (W t w ≠ ⊤ ∧ Z t w ∈ B) ↔ (fun _ : Nat => inverseLocalTime L t w) ∈ C
    simp [Z,hw,C]
  rw [h1,h2,h3]
  exact hreg
