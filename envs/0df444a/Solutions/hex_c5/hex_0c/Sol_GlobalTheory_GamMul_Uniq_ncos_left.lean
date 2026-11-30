-- Prove2me | solution 1 for GlobalTheory.GamMul.Uniq.ncos_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:52:56.486528+00:00
-- url     : https://prove2.me/submissions/88c76f50-6f42-4582-945a-0bfd0dd73539

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Uniq
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.GamMul.Uniq
theorem _root_.solution {N P : Subgroup G} {u g : G} (hu : u ∈ N) : u * g ∈ ncos N P ↔ g ∈ ncos N P := by
  constructor
  · rintro ⟨v, hv, c, hc, e⟩
    refine ⟨u⁻¹ * v, N.mul_mem (N.inv_mem hu) hv, c, hc, ?_⟩
    calc g = u⁻¹ * (u * g) := by group
      _ = u⁻¹ * (v * c) := by rw [e]
      _ = u⁻¹ * v * c := by group
  · rintro ⟨v, hv, c, hc, rfl⟩
    exact ⟨u * v, N.mul_mem hu hv, c, hc, by group⟩
end GlobalTheory.GamMul.Uniq
