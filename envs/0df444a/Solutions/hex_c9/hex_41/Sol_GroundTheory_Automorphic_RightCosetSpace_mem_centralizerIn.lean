-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.mem_centralizerIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:35:17.393578+00:00
-- url     : https://prove2.me/submissions/35d5a5b8-82d4-46c5-8860-ae35b17c9447

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution {Γ : Subgroup G} {γ δ : G} :
    δ ∈ centralizerIn Γ γ ↔ δ ∈ Γ ∧ δ⁻¹ * γ * δ = γ := by
  rw [centralizerIn, Subgroup.mem_inf, mem_centralizer_singleton_iff]
end GroundTheory.Automorphic.RightCosetSpace
