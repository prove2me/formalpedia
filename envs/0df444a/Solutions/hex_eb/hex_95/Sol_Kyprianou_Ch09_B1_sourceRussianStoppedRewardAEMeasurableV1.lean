-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianStoppedRewardAEMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:36:49.067655+00:00
-- url     : https://prove2.me/submissions/a253668e-7ec9-4722-9392-cb036a466b93

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology Pointwise Classical
open Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The actual stopped Russian reward is almost everywhere measurable in
the completed source filtration, using a Borel reconstruction of the
right-continuous observed running maximum from countably many samples. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (q x : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hx : 0 ≤ x) (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) :
    AEMeasurable (russianGain X q x τ) P := by
  rcases hBV with ⟨hd, _, _, hsplit, hS, _⟩
  have hXm (t : ℝ≥0) : Measurable (X t) := by
    suffices h : Measurable[F t] (X t) from h.mono (F.le t) le_rfl
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    apply le_sup_of_le_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
  let e : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have he : DenseRange e := TopologicalSpace.denseRange_denseSeq _
  obtain ⟨R, hRm, hR⟩ := borelInfimumReflectedStateFromDenseSamplesV1 e he x hx
  obtain ⟨E, hEm, hE⟩ := borelRightContinuousEvaluationFromDenseSamplesV1 e he
  have hτ' : IsStoppingTime F τ := hτ
  have hτm : Measurable τ := hτ'.measurable.mono hτ'.measurableSpace_le le_rfl
  let T : Ω → ℝ≥0 := fun w => (τ w).untopD 0
  have hTm : Measurable T := hτm.untopD _
  let U : Ω → ℝ≥0 × (ℕ → ℝ) := fun w => (T w, fun n => -X (e n) w)
  have hUm : Measurable U :=
    hTm.prodMk (measurable_pi_lambda _ (fun n => (hXm (e n)).neg))
  let G : Ω → ℝ := fun w => if τ w = ⊤ then 0 else
    Real.exp (-q * ((T w) : ℝ) + (R (U w) - E (U w)))
  have hGm : Measurable G := by
    apply Measurable.ite (measurableSet_eq_fun hτm measurable_const) measurable_const
    exact Real.continuous_exp.measurable.comp
      ((hTm.coe_nnreal_real.const_mul _).add ((hRm.comp hUm).sub (hEm.comp hUm)))
  apply hGm.aemeasurable.congr
  filter_upwards [hX.1.cadlag_ae, hsplit, hS] with w hw hsp hs
  have hVright (t : ℝ≥0) :
      ContinuousWithinAt (fun s => -X s w) (Ici t) t := (hw t).1.neg
  have hVB (t : ℝ≥0) :
      BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = -X s w} := by
    refine ⟨-d * (t : ℝ), ?_⟩
    rintro _ ⟨s, hst, rfl⟩
    have hs0 : 0 ≤ S s w := by simpa [hs.1] using hs.2 0 s bot_le
    have hm := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from by exact_mod_cast hst) hd.le
    rw [hsp s]
    linarith
  have hGeom (t : ℝ≥0) :
      reflectAtInf (fun s (_ : Unit) => -X s w) x t () - (-X t w) =
        max x (pathSupAt X (↑t : WithTop ℝ≥0) w) := by
    unfold reflectAtInf runningInf pathSupAt
    let A : Set ℝ := (fun s : ℝ≥0 => X s w) '' {s | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    have hNeg : {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = -X s w} = -A := by
      ext z
      change (∃ s : ℝ≥0, s ≤ t ∧ z = -X s w) ↔
        ∃ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧ X s w = -z
      constructor
      · rintro ⟨s, hs, he⟩
        exact ⟨s, WithTop.coe_le_coe.mpr hs, by linarith⟩
      · rintro ⟨s, hs, he⟩
        exact ⟨s, WithTop.coe_le_coe.mp hs, by linarith⟩
    change -X t w - min (sInf {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = -X s w}) (-x)
      - (-X t w) = max x (sSup A)
    rw [hNeg, Real.sInf_neg, min_neg_neg, max_comm]
    ring
  have hRan : R (U w) - E (U w) = max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w) := by
    dsimp [U]
    rw [hR (fun s => -X s w) hVright hVB (T w),
      hE (fun s => -X s w) hVright (T w)]
    exact hGeom (T w)
  cases ht : τ w with
  | top => simp [G, russianGain, ht]
  | coe t =>
    have hT : T w = t := by
      change (τ w).untopD 0 = t
      rw [ht]
      rfl
    have hNot : τ w ≠ (⊤ : WithTop ℝ≥0) := by
      rw [ht]
      exact WithTop.coe_ne_top
    have hGain : russianGain X q x τ w =
        Real.exp (-q * (t : ℝ) + max x (pathSupAt X (↑t : WithTop ℝ≥0) w)) := by
      unfold russianGain
      rw [ht]
    change (if τ w = ⊤ then 0 else Real.exp (-q * ((T w) : ℝ) +
      (R (U w) - E (U w)))) = russianGain X q x τ w
    rw [if_neg hNot, hRan, hT, hGain]
