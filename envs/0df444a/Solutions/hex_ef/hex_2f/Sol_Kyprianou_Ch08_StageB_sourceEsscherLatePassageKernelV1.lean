-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceEsscherLatePassageKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:59:05.0645+00:00
-- url     : https://prove2.me/submissions/24747546-b072-4ecb-8e1d-d23ac0568353

import Theorems.hex_df.hex_ec.Thm_Kyprianou_Ch08_StageB_sourceRestrictedFutureProductV1
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_37.hex_42.Thm_Kyprianou_Ch08_StageB_strictUpwardPassageAtDeterministicSplitV1
import Theorems.hex_43.hex_69.Thm_Kyprianou_Ch08_StageB_strictUpperCrossingDetectedOnDenseTimesV1
import Theorems.hex_ef.hex_ee.Thm_Kyprianou_Ch08_StageB_randomGapPassageProbabilityFromProductV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 mΩ) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[F t] A) :
    ∃ L : ℝ → Set Ω, Monotone L ∧
      (∀ a, NullMeasurableSet (L a) P) ∧
      ((⋃ a, L a) =ᵐ[P] univ) ∧
      (∀ a : ℝ, 0 ≤ a → ∀ᵐ ω ∂P,
        ω ∉ L a → tauPlus D.X a ω ≤ (t : WithTop ℝ≥0)) ∧
      (∀ a : ℝ, 0 ≤ a →
        P ((A ∩ L a) ∩ {ω | tauPlus D.X a ω ≠ ⊤}) =
          ∫⁻ ω in A ∩ L a, ENNReal.ofReal (Real.exp (-(Phi ψ 0 * (a - D.X t ω)))) ∂P) := by
  classical
  obtain ⟨S, hSC, hSD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  haveI : Countable S := hSC.to_subtype
  let I := {u : S // 0 < u.1}
  let J := {u : S // u.1 ≤ t}
  let c : I → ℝ≥0 := fun u => u.1.1
  let L : ℝ → Set Ω := fun a => {w | D.X t w ≤ a ∧ ∀ u : J, D.X u.1.1 w ≤ a}
  have hMono : Monotone L := by
    intro a b hab w hw
    exact ⟨hw.1.trans hab, fun u => (hw.2 u).trans hab⟩
  obtain ⟨hPast, hProd⟩ := sourceRestrictedFutureProductV1 (I := I) (E := ℝ) P D F hF
  have hX (u : ℝ≥0) : Measurable (D.X u) := (hPast u u le_rfl).mono (F.le u) le_rfl
  have hL (a : ℝ) : MeasurableSet[F t] (L a) := by
    have hLt : MeasurableSet[F t] {w | D.X t w ≤ a} := measurableSet_le (hPast t t le_rfl) measurable_const
    have hLj (u : J) : MeasurableSet[F t] {w | D.X u.1.1 w ≤ a} :=
      measurableSet_le (hPast u.1.1 t u.2) measurable_const
    rw [show L a = {w | D.X t w ≤ a} ∩ ⋂ u : J, {w | D.X u.1.1 w ≤ a} by
      ext w; simp [L]]
    exact hLt.inter (MeasurableSet.iInter hLj)
  have hCover : (⋃ a, L a) =ᵐ[P] univ := by
    filter_upwards [D.levy.cadlag_ae] with w hw
    apply propext
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨b, hb⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun u => D.X u w) hw t
      exact mem_iUnion.mpr ⟨b, ⟨hb ⟨t,le_rfl,rfl⟩, fun u => hb ⟨u.1.1,u.2,rfl⟩⟩⟩
  have hEarly (a : ℝ) (ha : 0 ≤ a) : ∀ᵐ w ∂P,
      w ∉ L a → tauPlus D.X a w ≤ (t : WithTop ℝ≥0) := by
    apply Filter.Eventually.of_forall
    intro w hw
    have hx0 : D.X 0 w = 0 := congrFun D.levy.start_zero w
    obtain ⟨u, hpu, hut, hu⟩ : ∃ u : ℝ≥0, 0 < u ∧ u ≤ t ∧ a < D.X u w := by
      by_contra hh
      apply hw
      have hval (u : ℝ≥0) (hut : u ≤ t) : D.X u w ≤ a := by
        rcases eq_or_lt_of_le (zero_le : 0 ≤ u) with he | hp
        · rw [← he, hx0]
          exact ha
        · exact le_of_not_gt (fun hgt => hh ⟨u,hp,hut,hgt⟩)
      exact ⟨hval t le_rfl, fun u => hval _ u.2⟩
    exact (strictUpwardPassageAtDeterministicSplitV1 D.X w a t).1 ⟨u,hpu,hut,hu⟩
  refine ⟨L, hMono, fun a => ((F.le t) _ (hL a)).nullMeasurableSet, hCover, hEarly, ?_⟩
  intro a ha
  let E := A ∩ L a
  let G := fun w => a - D.X t w
  let Y := fun w i => D.X (t + c i) w - D.X t w
  let Z := fun w i => D.X (c i) w
  have hEt : MeasurableSet[F t] E := hA.inter (hL a)
  have hE : MeasurableSet E := (F.le t) _ hEt
  have hGt : Measurable[F t] G := measurable_const.sub (hPast t t le_rfl)
  have hG : Measurable G := hGt.mono (F.le t) le_rfl
  have hY : Measurable Y := measurable_pi_lambda _ fun i => (hX _).sub (hX _)
  have hZ : Measurable Z := measurable_pi_lambda _ fun i => hX _
  have hφ : ∀ g : ℝ, 0 ≤ g → P {w | ∃ i : I, g < Z w i} =
      ENNReal.ofReal (Real.exp (-(Phi ψ 0 * g))) := by
    intro g hg
    let H : Set Ω := {w | ∃ i : I, g < Z w i}
    have hH : MeasurableSet H := by
      rw [show H = ⋃ i : I, {w | g < Z w i} by ext w; simp [H]]
      exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (hX (c i))
    have hAE : (fun w => discountedAt 0 (tauPlus D.X g w)) =ᵐ[P]
        H.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [D.levy.cadlag_ae] with w hw
      have he : tauPlus D.X g w ≠ ⊤ ↔ w ∈ H := by
        exact (strictUpperCrossingDetectedOnDenseTimesV1 (fun u => D.X u w)
          (fun u => (hw u).1) S hSD g).2
      by_cases h : tauPlus D.X g w = ⊤
      · simp [h, discountedAt, indicator_of_notMem (fun hw' => (he.mpr hw') h)]
      · rw [indicator_of_mem (he.mp h)]
        generalize tauPlus D.X g w = z at h ⊢
        cases z with
        | top => exact (h rfl).elim
        | coe u => simp [discountedAt]
    have hInt := integral_congr_ae hAE
    rw [(sourceUpperPassageTransformV1 Ω P D ψ hψ).2 0 le_rfl g hg,
      integral_indicator hH, setIntegral_const, smul_eq_mul, mul_one] at hInt
    have hz : (P H).toReal = Real.exp (-(Phi ψ 0 * g)) := by
      simpa only [Measure.real, neg_mul] using hInt.symm
    exact (ENNReal.ofReal_toReal (measure_ne_top P H)).symm.trans (congrArg ENNReal.ofReal hz)
  have hG0 : ∀ᵐ w ∂(P.restrict E), 0 ≤ G w := by
    filter_upwards [ae_restrict_mem hE] with w hw
    exact sub_nonneg.mpr hw.2.1
  have hLate := randomGapPassageProbabilityFromProductV1 P E G Y Z
    hG.aemeasurable hY.aemeasurable hZ.aemeasurable (hProd t E hEt G hGt c) hG0 (Phi ψ 0) hφ
  have hEq : {w | tauPlus D.X a w ≠ ⊤} =ᵐ[P.restrict E] {w | ∃ i : I, G w < Y w i} := by
    filter_upwards [ae_restrict_mem hE, ae_restrict_of_ae (μ := P) D.levy.cadlag_ae] with w hw hcd
    have hNo : ¬∃ u : ℝ≥0, 0 < u ∧ u ≤ t ∧ a < D.X u w := by
      intro hc
      rcases ((strictUpperCrossingDetectedOnDenseTimesV1 (fun u => D.X u w)
        (fun u => (hcd u).1) S hSD a).1 t).mp hc with ⟨_, ht⟩ | ⟨u, _, hut, hu⟩
      · exact (not_lt_of_ge hw.2.1) ht
      · exact (not_lt_of_ge (hw.2.2 ⟨u,hut.le⟩)) hu
    have hRight (u : ℝ≥0) : ContinuousWithinAt
        (fun v : ℝ≥0 => D.X (t + v) w - D.X t w) (Ici u) u := by
      apply ContinuousWithinAt.sub _ continuousWithinAt_const
      exact (hcd (t+u)).1.comp (continuous_const.add continuous_id).continuousWithinAt
        (fun v hv => by
          change t + u ≤ t + v
          exact add_le_add_right (show u ≤ v from hv) t)
    have hs := (strictUpwardPassageAtDeterministicSplitV1 D.X w a t).2
    have hYc := (strictUpperCrossingDetectedOnDenseTimesV1
      (fun u => D.X (t + u) w - D.X t w) hRight S hSD (G w)).2
    exact propext ((hs.trans (or_iff_right hNo)).trans hYc)
  rw [inter_comm E, ← Measure.restrict_apply' hE]
  exact (measure_congr hEq).trans hLate
