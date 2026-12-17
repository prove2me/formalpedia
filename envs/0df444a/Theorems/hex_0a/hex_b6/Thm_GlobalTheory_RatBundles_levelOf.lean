-- Prove2me | Theorems.hex_0a.hex_b6.Thm_GlobalTheory_RatBundles_levelOf
-- name    : GlobalTheory.RatBundles.levelOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:20:40.74098+00:00
-- url     : https://prove2.me/theorems/0ab60230-800a-51b6-8704-2117a46223a6
-- title:
--   Rat Bundles: level Of
-- statement:
--   The Rat Bundles construction uses the level Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalThetaSeriesOfTwistSeriesSideData.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalThetaSeriesOfTwistSeriesSideData.lean#L44-L45

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_37.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesBaseTwistedUniversalRationalStatement
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_56.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyExtAnd
import Definitions.hex_ca.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeTransformCuspFormsReadsCosetSum
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_b1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalThetaSeriesOfTwistSeriesSideData
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatBundles

theorem GlobalTheory.RatBundles.levelOf {D : D7} {X : RealSide D} {E : IntegralHeckeForms.XD D} (Y : SerSide X E) : Y.Z.ρ.LevelOf D.nexp := by sorry
