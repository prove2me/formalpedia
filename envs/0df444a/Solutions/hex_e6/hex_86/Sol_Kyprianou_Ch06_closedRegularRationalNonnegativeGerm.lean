-- Prove2me | solution 1 for Kyprianou.Ch06.closedRegularRationalNonnegativeGerm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:31:08.284745+00:00
-- url     : https://prove2.me/submissions/227ceee1-e22f-4e10-87ae-63f9e7deeb77

import Theorems.hex_63.hex_f6.Thm_Kyprianou_Ch06_onlyCompoundPoissonHasClosedNotOpenRegularity
import Theorems.hex_9f.hex_6f.Thm_Kyprianou_Ch06_openRegularAlmostSure
import Theorems.hex_c6.hex_c4.Thm_Kyprianou_Ch06_compoundPoissonZeroMarginalLowerBound
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Closed upward regularity gives a coordinate-measurable nonnegative right germ. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X) (hreg : IsRegularFor P X 0 (Ici 0)) :
    let G : Set (NNReal → ℝ) := {f | ∀ d : ℚ, 0 < d →
      ∃ q : ℚ, 0 < q ∧ q < d ∧ 0 ≤ f (Real.toNNReal (q:ℝ))}
    MeasurableSet G ∧ ∀ᵐ w ∂P, (fun t => X t w) ∈ G := by
  dsimp only
  let E (d : ℚ) : Set (NNReal → ℝ) := {f | ∃ q : ℚ, 0 < q ∧ q < d ∧
    0 ≤ f (Real.toNNReal (q:ℝ))}
  have hE (d : ℚ) : MeasurableSet (E d) := by
    have he : E d = ⋃ q : ℚ, (if 0 < q ∧ q < d then
        {f : NNReal → ℝ | 0 ≤ f (Real.toNNReal (q:ℝ))} else ∅) := by
      ext f
      simp only [E,mem_ofPred_eq,mem_iUnion]
      constructor
      · rintro ⟨q,hq,hqd,hf⟩
        exact ⟨q,by simp [hq,hqd,hf]⟩
      · rintro ⟨q,hq⟩
        split_ifs at hq with h
        · exact ⟨q,h.1,h.2,hq⟩
        · exact False.elim hq
    rw [he]
    apply MeasurableSet.iUnion
    intro q
    split_ifs
    · exact measurableSet_le measurable_const (measurable_pi_apply _)
    · exact MeasurableSet.empty
  have hG : MeasurableSet {f : NNReal → ℝ | ∀ d : ℚ, 0 < d → f ∈ E d} := by
    have he : {f : NNReal → ℝ | ∀ d : ℚ, 0 < d → f ∈ E d} =
        ⋂ d : ℚ, (if 0 < d then E d else univ) := by
      ext f
      simp only [mem_ofPred_eq,mem_iInter]
      constructor
      · intro h d
        split_ifs with hd
        · exact h d hd
        · exact mem_univ _
      · intro h d hd
        simpa [hd] using h d
    rw [he]
    exact MeasurableSet.iInter (fun d => by split_ifs; exact hE d; exact MeasurableSet.univ)
  refine ⟨hG,?_⟩
  have hrc : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t :=
    hX.2.2.2.2.mono (fun w hw t => (hw t).1)
  by_cases hOpen : IsRegularFor P X 0 (Ioi 0)
  · filter_upwards [openRegularAlmostSure P X hX.1 hX.2.1 hrc hOpen,hrc] with w hw hc
    intro d hd
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    obtain ⟨t,ht,htd,htX⟩ := hw (Real.toNNReal (d:ℝ)) (Real.toNNReal_pos.mpr hd')
    have htd' : (t:ℝ) < (d:ℝ) := by
      simpa [Real.coe_toNNReal _ hd'.le] using (NNReal.coe_lt_coe.mpr htd)
    have he := (hc t).tendsto (eventually_gt_nhds htX)
    obtain ⟨eps,heps,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    obtain ⟨q,hqt,hqd⟩ := exists_rat_btwn
      (lt_min (show (t:ℝ) < (t:ℝ)+eps by linarith) htd')
    have hq0 : 0 < (q:ℝ) := (NNReal.coe_nonneg t).trans_lt hqt
    let u := Real.toNNReal (q:ℝ)
    have hu : (u:ℝ) = (q:ℝ) := Real.coe_toNNReal _ hq0.le
    have htu : t ≤ u := NNReal.coe_le_coe.mp (hu ▸ hqt.le)
    have hdist : dist u t < eps := by
      rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
      linarith [hqd.trans_le (min_le_left ((t:ℝ)+eps) (d:ℝ))]
    exact ⟨q,by exact_mod_cast hq0,by exact_mod_cast hqd.trans_le (min_le_right _ _),
      (hsub ⟨hdist,htu⟩).le⟩
  · obtain ⟨r,hr⟩ := compoundPoissonZeroMarginalLowerBound P X
      (onlyCompoundPoissonHasClosedNotOpenRegularity P X hX hreg hOpen)
    have hm : Measurable (fun w t => X t w) := measurable_pi_lambda _ hX.1
    have hfull (d : ℚ) (hd : 0 < d) :
        P {w | (fun t => X t w) ∈ E d} = 1 := by
      let A := {w | (fun t => X t w) ∈ E d}
      apply le_antisymm (by simpa using measure_mono (μ := P) (subset_univ A))
      by_contra! hlt
      have ht : Continuous (fun x : ℝ => ENNReal.ofReal (Real.exp (-(r:ℝ)*x))) := ENNReal.continuous_ofReal.comp (by fun_prop)
      have he : ∀ᶠ x : ℝ in nhds 0, P A < ENNReal.ofReal (Real.exp (-(r:ℝ)*x)) :=
        ht.continuousAt (eventually_gt_nhds (by simpa using hlt))
      obtain ⟨eps,heps,hsub⟩ := Metric.mem_nhds_iff.mp he
      have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
      obtain ⟨q,hq,hqd⟩ := exists_rat_btwn (lt_min heps hd')
      have hdist : dist (q:ℝ) 0 < eps := by
        rw [Real.dist_eq,sub_zero,abs_of_pos hq]
        exact hqd.trans_le (min_le_left _ _)
      have hlow := hsub hdist
      have hupper := (hr (Real.toNNReal (q:ℝ))).trans (measure_mono (show
          {w | X (Real.toNNReal (q:ℝ)) w=0} ⊆ A from by
        intro w hw
        exact ⟨q,by exact_mod_cast hq,by exact_mod_cast hqd.trans_le (min_le_right _ _),hw ▸ le_rfl⟩))
      rw [Real.coe_toNNReal _ hq.le] at hupper
      exact (not_lt_of_ge hupper) hlow
    have hAE (d : ℚ) : ∀ᵐ w ∂P, 0 < d → (fun t => X t w) ∈ E d := by
      by_cases hd : 0 < d
      · have h := hfull d hd
        rw [← (show P univ = 1 from measure_univ)] at h
        have hmem : ∀ᵐ w ∂P, (fun t => X t w) ∈ E d :=
          (ae_iff_measure_eq (hm (hE d)).nullMeasurableSet).mpr h
        exact hmem.mono (fun _ hw _ => hw)
      · exact Eventually.of_forall fun _ hh => (hd hh).elim
    exact ae_all_iff.mpr hAE
