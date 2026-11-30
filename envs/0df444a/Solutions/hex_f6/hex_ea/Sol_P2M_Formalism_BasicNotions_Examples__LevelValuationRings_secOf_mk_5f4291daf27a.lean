-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__LevelValuationRings_secOf_mk_5f4291daf27a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:08:25.364824+00:00
-- url     : https://prove2.me/submissions/dfb19d54-5e32-408b-9263-194c774b98bd

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField QuadraticAlgebra
variable {G : Type} [Group G] [Finite G] (g : G)
namespace Formalism.BasicNotions.Examples₂.LevelValuationRings
theorem _root_.solution (T : Set G) (hT : Set.InjOn (fun x => (QuotientGroup.mk x : Quo g)) T) {x : G}
    (hx : x ∈ T) : secOf g T (QuotientGroup.mk x) = x := by
  have h : ∃ y ∈ T, (QuotientGroup.mk y : Quo g) = QuotientGroup.mk x := ⟨x, hx, rfl⟩
  unfold secOf
  rw [dif_pos h]
  exact hT h.choose_spec.1 hx h.choose_spec.2
end Formalism.BasicNotions.Examples₂.LevelValuationRings
