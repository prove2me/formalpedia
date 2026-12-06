-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceBoundedStoppedPositionMaximumMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:23:34.581313+00:00
-- url     : https://prove2.me/submissions/d14cc492-839d-4fc7-a51d-10d74aa0c101

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
import Mathlib.Probability.Process.Stopping
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology Pointwise Classical
open Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The position and running maximum evaluated at any bounded observation time A
that is measurable in the source past F(t) are also F(t)-measurable.
The observation need not itself be a stopping time. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (x : ℝ) (hx : 0 ≤ x) (t : ℝ≥0)
    (A : Ω → ℝ≥0) (hA : Measurable[F t] A) (hB : ∀ w, A w ≤ t) :
    Measurable[F t] (fun w => (X (A w) w, max x (pathSupAt X (↑(A w) : WithTop ℝ≥0) w))) := by
  rcases hBV with ⟨hd, _, _, hSplit, hS, _⟩
  have hPast (s : ℝ≥0) (hs : s ≤ t) : Measurable[F t] (X s) := by
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    apply le_sup_of_le_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  have hNull (C : Set Ω) (hC : P C = 0) : MeasurableSet[F t] C := by
    rw [hX.2.1 t]
    let N := toMeasurable P C
    have hNm : @MeasurableSet Ω mΩ N := measurableSet_toMeasurable P C
    have hN0 : P N = 0 := (measure_toMeasurable (μ := P) C).trans hC
    have hNC : C ⊆ N := subset_toMeasurable P C
    let mN := MeasurableSpace.generateFrom {B : Set Ω |
      ∃ N : Set Ω, @MeasurableSet Ω mΩ N ∧ P N = 0 ∧ B ⊆ N}
    have hm : @MeasurableSet Ω mN C := MeasurableSpace.measurableSet_generateFrom
      ⟨N, hNm, hN0, hNC⟩
    exact (show mN ≤ PerfCorrMSQ.natFiltr X t ⊔ mN from le_sup_right) C hm
  let e : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have he : DenseRange e := TopologicalSpace.denseRange_denseSeq _
  obtain ⟨R, hRm, hR⟩ := borelInfimumReflectedStateFromDenseSamplesV1 e he x hx
  obtain ⟨E, hEm, hE⟩ := borelRightContinuousEvaluationFromDenseSamplesV1 e he
  let V := fun (w : Ω) (s : ℝ≥0) => -X (min s t) w
  let U := fun (w : Ω) => (A w, fun n => V w (e n))
  have hUm : Measurable[F t] U := by
    letI : MeasurableSpace Ω := F t
    exact hA.prodMk (measurable_pi_lambda _ (fun n => (hPast _ (min_le_right _ _)).neg))
  let g : Ω → ℝ × ℝ := fun w => (-E (U w), R (U w) - E (U w))
  let f : Ω → ℝ × ℝ := fun w => (X (A w) w, max x (pathSupAt X (↑(A w) : WithTop ℝ≥0) w))
  have hgm : Measurable[F t] g := by
    letI : MeasurableSpace Ω := F t
    exact (hEm.comp hUm).neg.prodMk ((hRm.comp hUm).sub (hEm.comp hUm))
  have heq : g =ᵐ[P] f := by
    filter_upwards [hX.1.cadlag_ae, hSplit, hS] with w hw hSp hs
    have hRc (s : ℝ≥0) : ContinuousWithinAt (V w) (Ici s) s := by
      have hmin : Continuous (fun u : ℝ≥0 => min u t) := continuous_id.min continuous_const
      have hMaps : MapsTo (fun u : ℝ≥0 => min u t) (Ici s) (Ici (min s t)) :=
        fun _ hu => Set.mem_Ici.mpr (min_le_min (Set.mem_Ici.mp hu) le_rfl)
      have h0 : ContinuousWithinAt (fun u : ℝ≥0 => -X u w) (Ici (min s t)) (min s t) :=
        (hw (min s t)).1.neg
      exact ContinuousWithinAt.comp_of_eq (f := fun v : ℝ≥0 => min v t) (x := s) h0
        (hmin.continuousWithinAt (x := s) (s := Ici s)) hMaps rfl
    have hVB (b : ℝ≥0) :
        BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ b ∧ z = V w s} := by
      refine ⟨-d * (t : ℝ), ?_⟩
      rintro _ ⟨s, _, rfl⟩
      have h0 : 0 ≤ S (min s t) w := by simpa [hs.1] using hs.2 0 (min s t) bot_le
      have hm := mul_le_mul_of_nonneg_left
        (show ((min s t : ℝ≥0) : ℝ) ≤ t from by exact_mod_cast min_le_right s t) hd.le
      change -d * (t : ℝ) ≤ -X (min s t) w
      rw [hSp (min s t)]
      linarith
    have heval := hE (V w) hRc (A w)
    have href := hR (V w) hRc hVB (A w)
    have hXobs : -E (U w) = X (A w) w := by
      dsimp [U]
      rw [heval]
      simp [V, min_eq_left (hB w)]
    apply Prod.ext hXobs
    dsimp [g, U, f]
    rw [href, heval]
    unfold reflectAtInf runningInf pathSupAt
    let B : Set ℝ := (fun s : ℝ≥0 => X s w) ''
      {s | (s : WithTop ℝ≥0) ≤ (A w : WithTop ℝ≥0)}
    have hN : {z : ℝ | ∃ s : ℝ≥0, s ≤ A w ∧ z = V w s} = -B := by
      ext z
      change (∃ s : ℝ≥0, s ≤ A w ∧ z = -X (min s t) w) ↔
        ∃ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ (A w : WithTop ℝ≥0) ∧ X s w = -z
      constructor
      · rintro ⟨s,hs,hz⟩
        rw [min_eq_left (hs.trans (hB w))] at hz
        exact ⟨s,WithTop.coe_le_coe.mpr hs,by linarith⟩
      · rintro ⟨s,hs,hz⟩
        have hsa := WithTop.coe_le_coe.mp hs
        refine ⟨s,hsa,?_⟩
        rw [min_eq_left (hsa.trans (hB w))]
        linarith
    change V w (A w) - min (sInf {z : ℝ | ∃ s : ℝ≥0, s ≤ A w ∧ z = V w s}) (-x)
      - V w (A w) = max x (sSup B)
    rw [hN, Real.sInf_neg, min_neg_neg, max_comm]
    ring
  let D : Set Ω := {w | ¬ g w = f w}
  have hD : P D = 0 := ae_iff.mp heq
  change Measurable[F t] f
  intro C hC
  have hPre : f ⁻¹' C = ((g ⁻¹' C) \ D) ∪ ((f ⁻¹' C) ∩ D) := by
    ext w
    by_cases hw : g w = f w <;> simp [D, hw]
  rw [hPre]
  have hgC : MeasurableSet[F t] (g ⁻¹' C) := hgm hC
  have hDn : MeasurableSet[F t] D := hNull D hD
  have hCn : MeasurableSet[F t] ((f ⁻¹' C) ∩ D) :=
    hNull _ (measure_mono_null inter_subset_right hD)
  letI : MeasurableSpace Ω := F t
  exact (hgC.diff hDn).union hCn
