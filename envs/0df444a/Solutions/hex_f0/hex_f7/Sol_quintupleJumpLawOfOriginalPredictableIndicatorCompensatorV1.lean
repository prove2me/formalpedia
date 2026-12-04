-- Prove2me | solution 1 for quintupleJumpLawOfOriginalPredictableIndicatorCompensatorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:51:31.559848+00:00
-- url     : https://prove2.me/submissions/323126c6-4a36-4002-8610-b118ba612e9f

import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_8c.hex_30.Thm_quintupleActualJumpRectangleCountV1
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Set Filter Kyprianou.Ch04 Kyprianou.Ch07
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

private theorem probabilityEqLIntegralOfAECountIndicatorV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (c : Ω → ENNReal) (hC : AEMeasurable c P)
    (A : Set Ω) (h : c =ᵐ[P] A.indicator (fun _ => (1 : ENNReal))) :
    P A = ∫⁻ w, c w ∂P := by
  classical
  let E := (hC.mk c) ⁻¹' ({1} : Set ENNReal)
  have hE : MeasurableSet E := (measurableSet_singleton 1).preimage hC.measurable_mk
  have hAE : A =ᵐ[P] E := by
    filter_upwards [h,hC.ae_eq_mk] with w hw hmk
    have heq : hC.mk c w = A.indicator (fun _ => (1 : ENNReal)) w := hmk.symm.trans hw
    change A w = E w
    apply propext
    change w ∈ A ↔ hC.mk c w ∈ ({1} : Set ENNReal)
    by_cases hwa : w ∈ A <;> simp [heq,Set.indicator,hwa]
  rw [measure_congr hAE, ← lintegral_indicator_one hE]
  apply lintegral_congr_ae
  filter_upwards [hAE,h] with w he hw
  have hwe : w ∈ A ↔ w ∈ E := Iff.of_eq he
  rw [hw]
  by_cases ha : w ∈ A
  · rw [indicator_of_mem ha, indicator_of_mem (hwe.mp ha)]
    rfl
  · rw [indicator_of_notMem ha, indicator_of_notMem (fun hE => ha (hwe.mpr hE))]

noncomputable section
local instance quintupleAssemblyPropDec (p : Prop) : Decidable p := Classical.propDecidable p


open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
noncomputable section

private theorem quintuplePrePassageRectangleKernelPredictableV1
    {Ω : Type} [MeasurableSpace Ω] (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (G : NNReal → Ω → NNReal) (H L : NNReal → Ω → ℝ)
    (hG : IsStronglyPredictable F G) (hH : IsStronglyPredictable F H)
    (hL : IsStronglyPredictable F L)
    (x : ℝ) (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (ht : MeasurableSet At) (hs : MeasurableSet As) (hu : MeasurableSet Au)
    (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    Measurable[F.predictable.prod inferInstance] (fun q : (NNReal × Ω) × ℝ =>
      let t := q.1.1
      let g := G t q.1.2
      let high := H t q.1.2
      let d := high - L t q.1.2
      let v := x - high + d
      let u := q.2 - v
      if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
          (x - high) ∈ Ay ∧ v ∈ Av ∧ 0 < u ∧ u ∈ Au
      then (1 : ENNReal) else 0) := by
  letI m : MeasurableSpace ((NNReal × Ω) × ℝ) := F.predictable.prod inferInstance
  have hT : IsStronglyPredictable F (fun t (_ : Ω) => t) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (by intro t; exact stronglyMeasurable_const) (by intro w t; exact continuous_id.continuousWithinAt)
  have htime : Measurable (fun q : (NNReal × Ω) × ℝ => q.1.1) :=
    (show StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => p.1) from hT).measurable.comp measurable_fst
  have hg : Measurable (fun q : (NNReal × Ω) × ℝ => G q.1.1 q.1.2) :=
    (show StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => G p.1 p.2) from hG).measurable.comp measurable_fst
  have hh : Measurable (fun q : (NNReal × Ω) × ℝ => H q.1.1 q.1.2) :=
    (show StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => H p.1 p.2) from hH).measurable.comp measurable_fst
  have hl : Measurable (fun q : (NNReal × Ω) × ℝ => L q.1.1 q.1.2) :=
    (show StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => L p.1 p.2) from hL).measurable.comp measurable_fst
  have hd := hh.sub hl
  have h_y := hh.const_sub x
  have h_v := h_y.add hd
  have h_u := (measurable_snd : Measurable (fun q : (NNReal × Ω) × ℝ => q.2)).sub h_v
  apply Measurable.ite _ measurable_const measurable_const
  exact (ht.preimage (htime.sub hg)).inter ((hs.preimage hg).inter
    ((measurableSet_le measurable_const hh).inter ((measurableSet_le hh measurable_const).inter
      ((measurableSet_le measurable_const hd).inter ((hy.preimage h_y).inter ((hv.preimage h_v).inter
        ((measurableSet_lt measurable_const h_u).inter (hu.preimage h_u))))))))


theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X L : NNReal → Ω → ℝ) (ν : Measure ℝ)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hPath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      Measurable (fun t => X t w) ∧ Measurable (fun t => L t w) ∧
      (∀ t : NNReal, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w))) ∧
      ∀ t : NNReal, BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w})
    (hG : IsStronglyPredictable F (fun t w => sSup {r : NNReal |
        r < t ∧ X r w = Kyprianou.Ch06.runningMaximum X r w}))
    (hH : IsStronglyPredictable F (fun t w => sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}))
    (hL : IsStronglyPredictable F L)
    (hComp : ∀ E : Set ((NNReal × Ω) × ℝ), MeasurableSet[F.predictable.prod inferInstance] E →
      let S (w : Ω) : Set (ℝ × ℝ) := {z | ((z.1.toNNReal,w),z.2) ∈ E}
      AEMeasurable (fun w => pathJumpMeasure X L w (S w)) P ∧
      (∫⁻ w, pathJumpMeasure X L w (S w) ∂P) =
        ∫⁻ w, ∫⁻ u : ℝ in Ioi 0, ν {z : ℝ | ((u.toNNReal,w),z) ∈ E} ∂volume ∂P)
    (x : ℝ) (hx : 0 < x) (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (hAt : MeasurableSet At) (hAs : MeasurableSet As) (hAu : MeasurableSet Au)
    (hAv : MeasurableSet Av) (hAy : MeasurableSet Ay) (hPos : Au ⊆ Ioi (0 : ℝ)) :
    P {w | let lifetime : Ω → WithTop NNReal := fun _ => ⊤
      let tau := Kyprianou.Ch05.passageFiniteTime X lifetime x w
      let g := lastMaximumContactBeforeUpcrossing X x w
      let high := maximumBeforeUpcrossing X x w
      Kyprianou.Ch05.PassageFinite X lifetime x w ∧
      (tau - g) ∈ At ∧ g ∈ As ∧ (X tau w - x) ∈ Au ∧ (x - L tau w) ∈ Av ∧
        (x - high) ∈ Ay} =
    ∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
      let t := u.toNNReal
      let g := sSup {r : NNReal | r < t ∧ X r w = Kyprianou.Ch06.runningMaximum X r w}
      let high := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
      let d := high - L t w
      if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
        (x - high) ∈ Ay ∧ (x - high + d) ∈ Av
      then ν {z : ℝ | 0 < z - (x - high + d) ∧ z - (x - high + d) ∈ Au}
      else 0 ∂volume ∂P := by
  let G (t : NNReal) (w : Ω) := sSup {r : NNReal | r < t ∧ X r w = Kyprianou.Ch06.runningMaximum X r w}
  let H (t : NNReal) (w : Ω) := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
  let E : Set ((NNReal × Ω) × ℝ) := {p |
    let t := p.1.1
    let w := p.1.2
    let g := G t w
    let h := H t w
    let d := h - L t w
    let v := x - h + d
    let u := p.2 - v
    (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ h ∧ h ≤ x ∧ 0 ≤ d ∧ (x - h) ∈ Ay ∧
      v ∈ Av ∧ 0 < u ∧ u ∈ Au}
  have hKernel := quintuplePrePassageRectangleKernelPredictableV1 F G H L
    hG hH hL x At As Au Av Ay hAt hAs hAu hAv hAy
  have hE : MeasurableSet[F.predictable.prod inferInstance] E := by
    have hEq : E = (fun p => if p ∈ E then (1 : ENNReal) else 0) ⁻¹' {1} := by
      ext p
      by_cases hp : p ∈ E <;> simp [hp]
    rw [hEq]
    exact (measurableSet_singleton 1).preimage hKernel
  have hId : @Measurable ((NNReal × Ω) × ℝ) ((NNReal × Ω) × ℝ)
      inferInstance (F.predictable.prod inferInstance) id := by
    change @Measurable ((NNReal × Ω) × ℝ) ((NNReal × Ω) × ℝ)
      inferInstance (F.predictable.prod inferInstance) (fun p => (p.1,p.2))
    exact (measurable_fst.mono le_rfl F.predictable_le_prod).prodMk measurable_snd
  have hEa : MeasurableSet E := hE.preimage hId
  let S (w : Ω) : Set (ℝ × ℝ) := {z | ((z.1.toNNReal,w),z.2) ∈ E}
  have hS (w : Ω) : MeasurableSet (S w) :=
    hEa.preimage (((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
      measurable_const).prodMk measurable_snd)
  obtain ⟨hc,hMean⟩ := hComp E hE
  have hRight : (∫⁻ w, ∫⁻ u : ℝ in Ioi 0, ν {z | ((u.toNNReal,w),z) ∈ E} ∂volume ∂P) =
    (∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
      let t := u.toNNReal
      let g := G t w
      let high := H t w
      let d := high - L t w
      if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
        (x - high) ∈ Ay ∧ (x - high + d) ∈ Av
      then ν {z : ℝ | 0 < z - (x - high + d) ∧ z - (x - high + d) ∈ Au}
      else 0 ∂volume ∂P) := by
    apply lintegral_congr
    intro w
    apply lintegral_congr
    intro u
    dsimp only
    let t := u.toNNReal
    let g := G t w
    let high := H t w
    let d := high - L t w
    let v := x - high + d
    let R : Prop := (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
      (x - high) ∈ Ay ∧ v ∈ Av
    have hr (z : ℝ) : ((t,w),z) ∈ E ↔ R ∧ 0 < z - v ∧ z - v ∈ Au := by
      dsimp [E,R,t,g,high,d,v]
      tauto
    change ν {z : ℝ | ((t,w),z) ∈ E} = if R then _ else 0
    simp_rw [hr]
    have hv : v = x - L u.toNNReal w := by dsimp [v,d,t]; ring
    by_cases hR : R <;> simp [hR,hv]
  rw [← hRight, ← hMean]
  apply probabilityEqLIntegralOfAECountIndicatorV1 P _ hc
  filter_upwards [hPath] with w hw
  rcases hw with ⟨hw0,hwX,hwL,hwLL,hwH⟩
  have hCnt := quintupleActualJumpRectangleCountV1 X L w x hw0 hx hwX hwL hwLL hwH
    (fun t => G t w) At As Au Av Ay hPos (hS w)
  have hCnt' : pathJumpMeasure X L w (S w) = _ := hCnt
  change pathJumpMeasure X L w (S w) = _
  let life : Ω → WithTop NNReal := fun _ => ⊤
  let tau := Kyprianou.Ch05.passageFiniteTime X life x w
  let good : Prop := Kyprianou.Ch05.PassageFinite X life x w ∧
    (tau - G tau w) ∈ At ∧ G tau w ∈ As ∧ (X tau w - x) ∈ Au ∧
    (x - L tau w) ∈ Av ∧ (x - H tau w) ∈ Ay
  unfold Set.indicator
  by_cases hg : good
  · convert hCnt' using 1
    exact (if_pos (show good from hg)).trans (if_pos (show good from hg)).symm
  · convert hCnt' using 1
    exact (if_neg (show ¬ good from hg)).trans (if_neg (show ¬ good from hg)).symm

