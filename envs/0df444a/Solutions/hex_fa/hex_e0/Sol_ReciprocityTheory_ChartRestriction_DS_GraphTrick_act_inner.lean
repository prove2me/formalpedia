-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.GraphTrick.act_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:39:45.181134+00:00
-- url     : https://prove2.me/submissions/2542f68f-73d3-421b-a7fd-ccfa4e986746

import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_73.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SqIntA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.GraphTrick
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ρ : G → (H →L[ℂ] H)) (hR : ∀ h : G, MeasurePreserving (fun g => g * h) μ μ)
variable {ρ}
namespace ReciprocityTheory.ChartRestriction.DS.GraphTrick
theorem _root_.solution (hiso : ∀ g v, ‖ρ g v‖ = ‖v‖) (h : G) (p q : WithLp 2 (H × Lp ℂ 2 μ)) :
    ⟪act ρ hR h p, act ρ hR h q⟫_ℂ = ⟪p, q⟫_ℂ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  show ⟪ρ h p.fst, ρ h q.fst⟫_ℂ + ⟪rt hR h p.snd, rt hR h q.snd⟫_ℂ = ⟪p.fst, q.fst⟫_ℂ + ⟪p.snd, q.snd⟫_ℂ
  have e1 : ⟪ρ h p.fst, ρ h q.fst⟫_ℂ = ⟪p.fst, q.fst⟫_ℂ :=
    ({ toLinearMap := (ρ h : H →ₗ[ℂ] H), norm_map' := hiso h } : H →ₗᵢ[ℂ] H).inner_map_map p.fst q.fst
  rw [e1, (rt hR h).inner_map_map p.snd q.snd]
end ReciprocityTheory.ChartRestriction.DS.GraphTrick
