-- Prove2me | Theorems.hex_09.hex_1b.Thm_GlobalTheory_GSep_DeepDivG_valLoc_stalk
-- name    : GlobalTheory.GSep.DeepDivG.valLoc_stalk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:32:33.206631+00:00
-- url     : https://prove2.me/theorems/091bd4aa-8a22-5a2e-8f40-56500c29f42b
-- title:
--   Deep Div G: val Loc stalk
-- statement:
--   The Deep Div G construction uses the val Loc stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTowerDividingLabelStaysDividing.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTowerDividingLabelStaysDividing.lean#L21-L31

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_63.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThNeZero
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupDividingLabelPersistsDeeperLevel
import Definitions.hex_db.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivTorsion
import Definitions.hex_e6.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTowerDividingLabelStaysDividing
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_85.hex_f2.Thm_GlobalTheory_PowUnif_EvenAlong_stalk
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
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.DeepDivG

theorem GlobalTheory.GSep.DeepDivG.valLoc_stalk (X₁ : GSet) {z₁ : X₁.M.Z} {V : Type} [CommRing V] [IsLocalRing V]
    (ev : X₁.M.Z.presheaf.stalk z₁ →+* V) (h) (s : X₁.M.Z.presheaf.stalk z₁) :
    RatModel.valLoc (spMap ev ≫ X₁.M.Z.fromSpecStalk z₁) z₁ h (X₁.M.stalkEquiv z₁ s) = ev s := by sorry
