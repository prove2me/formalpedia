-- Prove2me | Theorems.hex_1d.hex_b9.Thm_UpperTheory_Gal_crystallineComparison_Mod_pullIsog_of
-- name    : UpperTheory.Gal.crystallineComparison.Mod.pullIsog_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:45:36.843473+00:00
-- url     : https://prove2.me/theorems/1db9dc63-913a-53f7-b91b-01225dc21ab1
-- title:
--   Mod: pull Isog of
-- statement:
--   The Mod construction uses the pull Isog of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/MPullIsog.lean#L17-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/MPullIsog.lean#L17-L79

import Mathlib
import Definitions.hex_b4.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PairCalc
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPotentialBlockDecomposition
import Definitions.hex_ac.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeomClausesIff
import Definitions.hex_39.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackTer
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerProjectionsGroupPullback
import Definitions.hex_f9.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MPullIsog
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory.IwLevel (InSub IsIsogDeg)
open GlobalTheory.AbDual (evc IsAdditive swap)
attribute [local instance] Ideal.Quotient.field
open UpperTheory.Gal.crystallineComparison UpperTheory.Gal.crystallineComparison.Mod
open GlobalTheory.CechPic GlobalTheory.UPel.HT.ES.PIsogExt

theorem UpperTheory.Gal.crystallineComparison.Mod.pullIsog_of :
    PullIsog := by sorry
