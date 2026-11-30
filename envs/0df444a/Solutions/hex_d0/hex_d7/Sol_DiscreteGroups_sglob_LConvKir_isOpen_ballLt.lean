-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvKir.isOpen_ballLt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:45:31.976456+00:00
-- url     : https://prove2.me/submissions/ca6ea795-4ca1-478f-bc8d-ee67e0979299

import Mathlib
import Definitions.hex_bc.hex_65.Def_Development_DiscreteGroups_GlobalIrreducibility_InHCorner
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_6c.hex_9f.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands ValuativeRel Filter Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.LConvKir
theorem _root_.solution (γ : (ValueGroupWithZero k)ˣ) : IsOpen ((ballLt γ : AddSubgroup k) : Set k) :=
  (ballLt γ).isOpen_of_mem_nhds (g := 0) ((IsValuativeTopology.mem_nhds_zero_iff _).2 ⟨γ, fun _ hx => hx⟩)
end DiscreteGroups.sglob.LConvKir
