-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.pull_of_isImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:01:32.743325+00:00
-- url     : https://prove2.me/submissions/db102b79-3ae0-4bc6-a9d6-195b12944cf8

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Theorems.hex_f8.hex_a8.Thm_GlobalTheory_IsAmpleLB_pull_of_isImmersion_of_compactSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw GlobalTheory.ProjSpace GlobalTheory.LBGerm
variable {X Y Z S : Scheme.{0}}
variable {L : LB X}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (h : IsAmpleLB L) (f : Y ⟶ X) [IsImmersion f] [QuasiCompact f] :
    IsAmpleLB (L.pull f) := by
  have := h.compactSpace
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  exact h.pull_of_isImmersion_of_compactSpace f
end IsAmpleLB
end GlobalTheory
