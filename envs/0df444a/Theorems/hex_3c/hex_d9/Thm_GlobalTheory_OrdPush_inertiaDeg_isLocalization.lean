-- Prove2me | Theorems.hex_3c.hex_d9.Thm_GlobalTheory_OrdPush_inertiaDeg_isLocalization
-- name    : GlobalTheory.OrdPush.inertiaDeg_isLocalization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:57:57.320246+00:00
-- url     : https://prove2.me/theorems/3cd98c15-9ff4-5540-b7c7-171fbd4953f8
-- title:
--   Ord Push: inertia Deg is Localization
-- statement:
--   The Ord Push construction uses the inertia Deg is Localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumOrdPullbackMulResidueDegreeCodimOne.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumOrdPullbackMulResidueDegreeCodimOne.lean#L35-L58

import Mathlib
import Definitions.hex_59.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrdMulInertiaDegEqFinrankMulOrd
import Definitions.hex_7a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeEqInertiaDegAffineChart
import Definitions.hex_1a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaDegBotEqFinrankFiniteDomain
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_1d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrdPullbackMulResidueDegreeCodimOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix
open GlobalTheory GlobalTheory.OrdPush

theorem GlobalTheory.OrdPush.inertiaDeg_isLocalization {S : Type*} [CommRing S] (M : Submonoid S) (B : Type*)
    [CommRing B] [Algebra S B] [IsLocalization M B] (Q : Ideal B) [Q.IsPrime] :
    Q.inertiaDeg S = 1 := by sorry
