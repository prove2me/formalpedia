-- Prove2me | solution 1 for GlobalTheory.isProper_of_veryAmpleBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:48:04.408924+00:00
-- url     : https://prove2.me/submissions/810336bf-4981-4108-895f-ba4f84fa64d1

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Theorems.hex_9d.hex_61.Thm_GlobalTheory_isProjOver_iff_isProper_and_exists_isAmpleLB
import Theorems.hex_39.hex_9b.Thm_GlobalTheory_ProjSpace_isProjOver_of_veryAmpleBy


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
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
theorem _root_.solution {R : Type} [CommRing R] {f : X ⟶ Sp R} {L : LB X} {M : ℕ}
    {s : Fin (M + 1) → L.Sec} (h : VeryAmpleBy f L s) : IsProper f :=
  ((isProjOver_iff_isProper_and_exists_isAmpleLB f).1 (isProjOver_of_veryAmpleBy h)).1
end GlobalTheory
