-- Prove2me | solution 1 for Noba2018.Periodic.continuous_at_observations_of_no_fixed_jumps
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:04:02.764088+00:00
-- url     : https://prove2.me/submissions/0a626fa8-37df-44d6-9f85-3424b2aaffe1

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_fc.hex_4b.Thm_Kyprianou_Ch08_StageB_cadlagCylinderJumpJointMeasurableV1

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- All observation times avoid jumps of the underlying Lévy process almost surely.
Work on the càdlàg cylinder path space to justify joint measurability, and use
the actual clock/path independence, rather than postulating a replacement clock. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hFixed : ∀ t : ℝ≥0, 0 < t → ∀ᵐ w ∂P,
      L.X t w - Function.leftLim (L.X · w) t = 0) :
    ∀ᵐ ω ∂P, ∀ n, ContinuousAt (fun t => L.X t ω) (T n ω) := by
  obtain ⟨_,hTm,hpath,_,_,hI,_⟩ := hT
  letI : IsProbabilityMeasure P := L.isProbability
  have hc : ∀ ω : Ω, IsCadlag (fun t : ℝ≥0 => L.X t ω) := by
    intro ω t
    refine ⟨L.rightCont ω t,?_⟩
    by_cases ht : 0 < t
    · exact L.leftLim ω t ht
    · have h0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      refine ⟨L.X 0 ω, ?_⟩
      have he : Iio (0 : ℝ≥0) = ∅ := by simp
      simp [he]
  let C := {f : ℝ≥0 → ℝ // IsCadlag f}
  let G : Ω → C := fun ω => ⟨fun t => L.X t ω,hc ω⟩
  have hG : Measurable G :=
    (measurable_pi_lambda _ fun t => L.adapted.measurable (i := t)).subtype_mk
  let J := fun p : ℝ≥0 × C => p.2.1 p.1 - Function.leftLim p.2.1 p.1
  have hJ : Measurable J := Kyprianou.Ch08.StageB.cadlagCylinderJumpJointMeasurableV1
  have hJ0 : MeasurableSet {p | J p = 0} := measurableSet_eq_fun hJ measurable_const
  have hAt (t : ℝ≥0) : ∀ᵐ ω ∂P, J (t,G ω) = 0 := by
    by_cases ht : 0 < t
    · exact hFixed t ht
    · have h0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      refine Eventually.of_forall fun ω => ?_
      dsimp [J,G]
      rw [leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le), sub_self]
  refine ae_all_iff.2 fun n => ?_
  have hIn : IndepFun (T n) G P := by
    have h := hI.comp (measurable_pi_apply n)
      (measurable_id : Measurable (id : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ)))
    rw [IndepFun_iff_Indep] at h ⊢
    change Indep (MeasurableSpace.comap (T n) inferInstance)
      ((MeasurableSpace.comap (Subtype.val : C → (ℝ≥0 → ℝ)) inferInstance).comap G) P
    rw [MeasurableSpace.comap_comp]
    exact h
  have hm : Measurable (fun ω => (T n ω,G ω)) := (hTm n).prodMk hG
  letI : IsProbabilityMeasure (P.map G) := Measure.isProbabilityMeasure_map hG.aemeasurable
  have hCorr : ∀ᵐ p ∂P.map (fun ω => (T n ω,G ω)), J p = 0 := by
    rw [hIn.map_prod_eq_prod_map_map (hTm n).aemeasurable hG.aemeasurable]
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae hJ0).2
    exact Eventually.of_forall fun t =>
      (ae_map_iff hG.aemeasurable (measurableSet_eq_fun
        (hJ.comp measurable_prodMk_left) measurable_const)).2 (hAt t)
  filter_upwards [ae_of_ae_map hm.aemeasurable hCorr] with ω hω
  have heq : Function.leftLim (fun t => L.X t ω) (T n ω) = L.X (T n ω) ω :=
    (sub_eq_zero.mp hω).symm
  have hLeft : ContinuousWithinAt (fun t => L.X t ω) (Iio (T n ω)) (T n ω) := by
    have h := tendsto_leftLim_of_tendsto (hc ω (T n ω)).2
    rw [heq] at h
    exact h
  rw [← continuousWithinAt_univ, ← Iio_union_Ici]
  exact hLeft.union (L.rightCont ω _)


