-- Prove2me | Theorems.hex_32.hex_0f.Thm_P2M_GlobalTheory_ConstTerm_isLift_fam_B_6d3b61fdabc6
-- name    : P2M_GlobalTheory_ConstTerm_isLift_fam_B_6d3b61fdabc6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:19:11.145258+00:00
-- url     : https://prove2.me/theorems/320f9bd3-de28-53cb-a298-3c31c1e60c0d
-- title:
--   P2 M Global Theory Const Term is Lift fam B 6d3b61fdabc6: P2 M Global Theory Const Term is Lift fam B 6d3b61fdabc6
-- statement:
--   The P2 M Global Theory Const Term is Lift fam B 6d3b61fdabc6 construction uses the P2 M Global Theory Const Term is Lift fam B 6d3b61fdabc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ToUnitCompLeft.lean#L100-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ToUnitCompLeft.lean#L100-L111

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_e3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToUnitCompLeft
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
open GlobalTheory GlobalTheory.ConstTerm
open FrameValue
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] {D₀ : Out.DegPre ℂ} {n : ℕ}
  (u : HolUnif D₀.P.A D₀.P.L n) {α₀ : D₀.X} {c : Fin n → ℂ}
omit [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]

theorem P2M_GlobalTheory_ConstTerm_isLift_fam_B_6d3b61fdabc6 (hc : u.ex c = D₀.c α₀) (z : Fin n → ℂ) :
    IsLift u (D₀.famφB α₀) (u.ex z).left ![z, z + c, c, 0] := by sorry

alias «GlobalTheory».«ConstTerm».«isLift_famφB» := P2M_GlobalTheory_ConstTerm_isLift_fam_B_6d3b61fdabc6
