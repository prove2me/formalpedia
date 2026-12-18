-- Prove2me | Theorems.hex_0a.hex_de.Thm_GlobalTheory_GSep_TwistIndep_stalk_isUnit
-- name    : GlobalTheory.GSep.TwistIndep.stalk_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T04:02:46.438488+00:00
-- url     : https://prove2.me/theorems/0ade8daa-8169-521b-ae33-41e6dc7a9270
-- title:
--   Twist Indep: stalk is Unit
-- statement:
--   The Twist Indep construction uses the stalk is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaSumZetaExponentIndepOfMember.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaSumZetaExponentIndepOfMember.lean#L48-L53

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_6d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSumExponentsDifferAffineTwoMembersStatement
import Definitions.hex_60.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSumZetaPowerResidueDividingLabelStatement
import Definitions.hex_91.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegMemDividingLabelsThetaSystemStatement
import Definitions.hex_7c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExistsTermsDividingGroupLabelStatement
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTwistWeightWellDefinedLatticeStatement
import Definitions.hex_1d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaSumZetaExponentIndepOfMember
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.TwistIndep

theorem GlobalTheory.GSep.TwistIndep.stalk_isUnit (X₁ : GSet) (z₁ : X₁.M.Z) {s : X₁.M.Z.presheaf.stalk z₁} {x : X₁.o₁}
    (hs : X₁.M.stalkHom z₁ s = algebraMap X₁.o₁ X₁.Ω₁ x) (hx : IsUnit x) : IsUnit s := by sorry
