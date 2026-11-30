-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__iotaH_hP_5444f81e0d6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:10:57.213291+00:00
-- url     : https://prove2.me/submissions/5817323b-b19a-459b-b211-d1b4e1b9ca49

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (S : Served D.host p) :
    D.R.iota (hP D p) = hOf D.host p := by
  obtain ⟨P, hP', hL, σ, hσ⟩ := exists_frob D.host p S.prime S.cls
  have hne : ∃ g, g ∈ frobSet D p := ⟨_, P, hP', hL, σ, hσ, rfl⟩
  obtain ⟨P₂, h1, h2, σ₂, hσ₂, he⟩ := Classical.epsilon_spec hne
  have hv := @frob_val _ D.host p S.prime S.cls P₂ h1 h2 σ₂ hσ₂
  unfold hP
  rw [Formalism.HC.Frame.iota_iotaInv, ← he, hv]
end Formalism.BasicNotions.Examples₂
