-- Prove2me | solution 1 for RefractedLevy2010.Bridges.prestateLebesgueAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:47:42.490139+00:00
-- url     : https://prove2.me/submissions/8379f6d0-807f-47f8-9daf-24a39d399a45

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_4b.hex_76.Thm_Kyprianou_Ch02_cadlagNNRealDiscontinuitiesCountableV1

open MeasureTheory Set Filter RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hL : ∀ t > 0, ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l)) :
    ∀ᵐ t ∂positiveTimeLebesgue, leftValue U t ω = U t ω := by
  have hμ0 (t : ℝ≥0) : positiveTimeLebesgue {t} = 0 := by
    unfold positiveTimeLebesgue
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
      Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _))]
    apply measure_mono_null (t := {((t : ℝ))})
    · rintro r ⟨hr,hr0⟩
      have he : r.toNNReal = t := hr
      exact mem_singleton_iff.mpr (by
        simpa only [Real.coe_toNNReal _ (mem_Ici.mp hr0)] using congrArg (fun s : ℝ≥0 => (s : ℝ)) he)
    · simp
  letI : NullSingletonClass positiveTimeLebesgue := ⟨hμ0⟩
  have hD := Kyprianou.Ch02.cadlagNNRealDiscontinuitiesCountableV1 (fun s => U s ω) hR hL
  have hDa : ∀ᵐ t ∂positiveTimeLebesgue, ContinuousAt (fun s => U s ω) t :=
    ae_iff.mpr (hD.measure_zero positiveTimeLebesgue)
  filter_upwards [hDa] with t ht
  by_cases h0 : t = 0
  · subst t; simp [leftValue]
  · haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,pos_iff_ne_zero.mpr h0⟩
    rw [leftValue,if_neg h0,(ht.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 (U t ω))).liminf_eq]
