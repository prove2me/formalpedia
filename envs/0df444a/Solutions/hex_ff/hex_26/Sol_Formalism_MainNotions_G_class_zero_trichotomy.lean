-- Prove2me | solution 1 for Formalism.MainNotions.G.class_zero_trichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:29:21.406587+00:00
-- url     : https://prove2.me/submissions/a76ffa1a-b570-406d-af79-a1535931d5ef

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.G
theorem _root_.solution {D : D7} {p : ℕ} (h : IsResidueClassZero D p) : HEv D p ∨ hP D p = 0 ∨ IsCs D p := by
  by_cases he : Even (addOrderOf (hP D p))
  · exact Or.inl he
  · by_cases h0 : hP D p = 0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨h, Nat.not_even_iff_odd.mp he, h0⟩)
end Formalism.MainNotions.G
