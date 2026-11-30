-- Prove2me | solution 1 for GlobalTheory.relAmple_iff_isAmpleLB_of_isAffine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:35:20.789897+00:00
-- url     : https://prove2.me/submissions/9963d732-8064-4cd3-8ce9-b94bee6258e3

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Theorems.hex_21.hex_aa.Thm_GlobalTheory_IsAmpleLB_pull_of_isPullback
import Theorems.hex_bd.hex_c2.Thm_GlobalTheory_relAmple_of_isAmpleLB
import Theorems.hex_0f.hex_28.Thm_GlobalTheory_isAmpleLB_of_relAmple_of_isAffine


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
variable {R : Type} [CommRing R] {L : LB X}
namespace GlobalTheory
theorem _root_.solution [IsAffine S] (A : Over S) [IsProper A.hom] {L : LB A.left}
    (hL : L.IsLB) : RelAmple A L ↔ IsAmpleLB L :=
  ⟨isAmpleLB_of_relAmple_of_isAffine A hL, fun h => relAmple_of_isAmpleLB A hL fun U hU =>
    have : IsAffine U := hU
    h.pull_of_isPullback (isPullback_morphismRestrict A.hom U).flip (g := U.ι)⟩
end GlobalTheory
