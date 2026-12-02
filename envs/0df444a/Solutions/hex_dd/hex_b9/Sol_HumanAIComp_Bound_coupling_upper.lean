-- Prove2me | solution 1 for HumanAIComp.Bound.coupling_upper
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T16:46:38.605354+00:00
-- url     : https://prove2.me/submissions/5fbb3279-7a75-4856-aa17-7806a300778c

import Definitions.hex_59.hex_50.Def_MongeKantorovichYao_Defs
import Mathlib
import Definitions.hex_59.hex_69.Def_HumanAIComp_Bound_MakarovBound
open MeasureTheory ProbabilityTheory Set Filter HumanAIComp.Bound
open scoped Topology ENNReal

private theorem gap_le (δ : ℝ) (a b : Measure ℝ) (x : ℝ) :
    cdf a x - cdf b (x+δ) ≤ makarovBound δ a b := by
  apply le_ciSup (f := fun x : ℝ => cdf a x - cdf b (x+δ)) _ x
  exact ⟨1,by rintro _ ⟨t,rfl⟩; linarith [cdf_le_one a t,cdf_nonneg b (t+δ)]⟩

private theorem gap_nonneg (δ : ℝ) (a b : Measure ℝ) : 0 ≤ makarovBound δ a b := by
  have lim : Tendsto (fun t : ℝ => cdf a t - cdf b (t+δ)) atTop (𝓝 (1-1)) :=
    (tendsto_cdf_atTop a).sub ((tendsto_cdf_atTop b).comp (tendsto_atTop_add_const_right atTop δ tendsto_id))
  simpa using le_of_tendsto' lim (gap_le δ a b)

theorem solution (μa μb : Measure ℝ) [IsProbabilityMeasure μa] [IsProbabilityMeasure μb]
    (δ : ℝ) (hδ : 0 ≤ δ) (hε : makarovBound δ μa μb < 1)
    (νa νb : Measure ℝ) (hνa : νa ≤ μa) (hνb : νb ≤ μb)
    (hma : νa Set.univ = ENNReal.ofReal (1 - makarovBound δ μa μb))
    (hmb : νb Set.univ = ENNReal.ofReal (1 - makarovBound δ μa μb))
    (ρ : Measure (ℝ × ℝ)) (hρa : ρ.map Prod.fst = νa) (hρb : ρ.map Prod.snd = νb)
    (hρ : ∀ᵐ p ∂ρ, p.2 - p.1 ≤ δ)
    (σ : Measure (ℝ × ℝ)) (hσa : σ.map Prod.fst = μa - νa) (hσb : σ.map Prod.snd = μb - νb) :
    ρ + σ ∈ MongeKantorovichYao.transferencePlans μa μb ∧
      (ρ + σ).real {p : ℝ × ℝ | δ < p.2 - p.1} ≤ makarovBound δ μa μb := by
  let e := makarovBound δ μa μb
  have he : 0 ≤ e := gap_nonneg ..
  letI := isFiniteMeasure_of_le μa hνa
  letI := isFiniteMeasure_of_le μb hνb
  have fst : (ρ+σ).map Prod.fst = μa := by
    rw [Measure.map_add _ _ measurable_fst,hρa,hσa,add_comm,Measure.sub_add_cancel_of_le hνa]
  have snd : (ρ+σ).map Prod.snd = μb := by
    rw [Measure.map_add _ _ measurable_snd,hρb,hσb,add_comm,Measure.sub_add_cancel_of_le hνb]
  have univFst (m : Measure (ℝ × ℝ)) : m.map Prod.fst univ = m univ := by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
  have prob : IsProbabilityMeasure (ρ+σ) := ⟨by rw [← univFst,fst,measure_univ]⟩
  refine ⟨⟨prob,fst,snd⟩,?_⟩
  let S := {p : ℝ × ℝ | δ < p.2 - p.1}
  have zero : ρ S = 0 := by simpa only [S,ae_iff,not_le] using hρ
  have rem : σ univ = ENNReal.ofReal e := by
    rw [← univFst,hσa,Measure.sub_apply MeasurableSet.univ hνa,measure_univ,hma]
    change 1 - ENNReal.ofReal (1-e) = _
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by dsimp [e]; linarith : 0 ≤ 1-e)]; congr 1; ring
  have hle : (ρ+σ) S ≤ ENNReal.ofReal e := by rw [Measure.add_apply,zero,zero_add,← rem]; exact measure_mono (subset_univ _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal he)
