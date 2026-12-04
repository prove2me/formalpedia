-- Prove2me | solution 1 for GlobalTheory.LevelRatio.exists_chart_heq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:22.809528+00:00
-- url     : https://prove2.me/submissions/be672446-7546-495a-875c-acfd479057d6

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_f5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemThetaShiftZero
import Definitions.hex_9e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPtsEquiv
import Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValTranslate
import Definitions.hex_63.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValMulGenVal
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValEqMulSvalSig
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LevelPointsOfArcEqPeriodDivLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.LevelRatio
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ConstFam GlobalTheory.ThetaTranslate
namespace GlobalTheory.LevelRatio
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] {L L' : RigLB G} (h : L = L') (i : L'.L.ι) :
    ∃ j : L.L.ι, HEq j i ∧ L.L.U j = L'.L.U i := by
  subst h
  exact ⟨i, HEq.rfl, rfl⟩
end GlobalTheory.LevelRatio
