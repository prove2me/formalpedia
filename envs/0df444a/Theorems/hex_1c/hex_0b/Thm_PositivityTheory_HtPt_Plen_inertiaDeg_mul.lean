-- Prove2me | Theorems.hex_1c.hex_0b.Thm_PositivityTheory_HtPt_Plen_inertiaDeg_mul
-- name    : PositivityTheory.HtPt.Plen.inertiaDeg_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:30:31.927262+00:00
-- url     : https://prove2.me/theorems/1c0b8857-ca4f-41d1-95d9-d3fc698bc742
-- title:
--   Plen: inertia Deg mul
-- statement:
--   The Plen construction uses the inertia Deg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PlenPlaces.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PlenPlaces.lean#L8-L23

import Definitions.hex_28.hex_f2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMaximalOfNeBot
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_a9.hex_1f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PlenPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Plen
open GroundTheory.FunctionField IsLocalRing IsDedekindDomain GroundTheory.Heights₂.Heights

theorem PositivityTheory.HtPt.Plen.inertiaDeg_mul (k A B : Type) [Field k] [CommRing A] [IsLocalRing A] [CommRing B]
    [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [Module.Finite A B]
    (𝔫 : Ideal B) [𝔫.IsMaximal] :
    𝔫.inertiaDeg A * Module.finrank k (ResidueField A) = Module.finrank k (B ⧸ 𝔫) := by sorry
