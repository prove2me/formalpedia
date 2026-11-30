-- Prove2me | Theorems.hex_1d.hex_56.Thm_GlobalTheory_AnPairing_famFn_comm
-- name    : GlobalTheory.AnPairing.famFn_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:46:55.910626+00:00
-- url     : https://prove2.me/theorems/1d56baa1-35d3-4c89-842f-06191bc1f54d
-- title:
--   An Pairing: fam Fn comm
-- statement:
--   The An Pairing construction uses the fam Fn comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPhiEqShift.lean#L257-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPhiEqShift.lean#L257-L270

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnPairing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open FrameValue TwistedTheta
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D : DegPre ℂ} [Module O D.X] {oa : D.OAct O} (d : GtDict D oa)

theorem GlobalTheory.AnPairing.famFn_comm (k : ℕ) [NeZero k] (la la' : d.A.La)
    {w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D ℂ (d.qk k la).g.b) (DegPre.lineε k))}
    {w' : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D ℂ (d.qk k la').g.b) (DegPre.lineε k))} (hw : w.IsGen) (hw' : w'.IsGen)
    {s s₁ s₂ s₃ s₄ : Fam D ℂ k} (h₁ : PhiRel D ℂ k (d.qk k la') w' s s₁) (h₂ : PhiRel D ℂ k (d.qk k la) w s₁ s₂)
    (h₃ : PhiRel D ℂ k (d.qk k la) w s s₃) (h₄ : PhiRel D ℂ k (d.qk k la') w' s₃ s₄) :
    s₂ = eTwoPi (-(d.A.EF la la' / k)) • s₄ := by sorry
