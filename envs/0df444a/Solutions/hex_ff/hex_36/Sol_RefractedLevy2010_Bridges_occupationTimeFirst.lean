-- Prove2me | solution 1 for RefractedLevy2010.Bridges.occupationTimeFirst
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:28:19.28273+00:00
-- url     : https://prove2.me/submissions/53891dc8-cc32-47f2-a461-7940fb6386e9

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Set Filter RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (q : ℝ) (T : Ω → ℝ≥0∞) (hT : Measurable T) (B : Set ℝ) (hB : MeasurableSet B) :
    occupation P U q T B =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(t : ℝ))) *
        P {ω | (t : ℝ≥0∞) < T ω ∧ U t ω ∈ B} ∂positiveTimeLebesgue := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ≥0 × Ω → ℝ≥0∞ := fun z =>
    if (z.1 : ℝ≥0∞) < T z.2 ∧ U z.1 z.2 ∈ B
    then ENNReal.ofReal (Real.exp (-q*(z.1 : ℝ))) else 0
  have hf : Measurable f :=
    ((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).exp.ennreal_ofReal).ite
      ((measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst) (hT.comp measurable_snd)).inter
        (hB.preimage hU)) measurable_const
  have hmap : positiveTimeLebesgue = Measure.map Real.toNNReal μ := by
    unfold positiveTimeLebesgue
    congr 1
    exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  have H : occupation P U q T B = ∫⁻ ω, (∫⁻ t, f (t,ω) ∂positiveTimeLebesgue) ∂P := by
    unfold occupation
    apply lintegral_congr
    intro ω
    rw [hmap]
    have hg : Measurable (fun t : ℝ≥0 => f (t,ω)) :=
      hf.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_map hg measurable_real_toNNReal]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have he : (t.toNNReal : ℝ≥0∞) = ENNReal.ofReal t := rfl
    dsimp only [f]
    rw [Real.coe_toNNReal _ ht0,he]
    by_cases hh : ENNReal.ofReal t < T ω ∧ U t.toNNReal ω ∈ B
    · rw [if_pos hh,if_pos ⟨hh.2,hh.1⟩]
    · rw [if_neg hh,if_neg (fun h => hh ⟨h.2,h.1⟩)]
  rw [H,hmap]
  have hfs : Measurable (Function.uncurry fun ω t => f (t,ω)) := hf.comp measurable_swap
  rw [lintegral_lintegral_swap hfs.aemeasurable]
  apply lintegral_congr
  intro t
  let A : Set Ω := {ω | (t : ℝ≥0∞) < T ω ∧ U t ω ∈ B}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const hT).inter <|
      hB.preimage (hU.comp (measurable_const.prodMk measurable_id))
  have hF : (fun ω => f (t,ω)) =
      A.indicator (fun _ => ENNReal.ofReal (Real.exp (-q*(t : ℝ)))) := by
    funext ω
    by_cases hw : ω ∈ A
    · rw [indicator_of_mem hw]
      exact if_pos hw
    · rw [indicator_of_notMem hw]
      exact if_neg hw
  rw [hF]
  rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
