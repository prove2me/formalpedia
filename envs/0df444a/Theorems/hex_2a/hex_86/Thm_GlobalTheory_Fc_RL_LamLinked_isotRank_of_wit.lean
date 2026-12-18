-- Prove2me | Theorems.hex_2a.hex_86.Thm_GlobalTheory_Fc_RL_LamLinked_isotRank_of_wit
-- name    : GlobalTheory.Fc.RL.LamLinked.isotRank_of_wit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:50:23.226561+00:00
-- url     : https://prove2.me/theorems/2a864c8f-e06e-536a-82f7-3780123cfc1a
-- title:
--   Lam Linked: isot Rank of wit
-- statement:
--   The Lam Linked construction uses the isot Rank of wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RealGroupInputsCombined.lean#L38-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RealGroupInputsCombined.lean#L38-L60

import Mathlib
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_92.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteTypesViaFullHeckeAlgebraEigensystemsStatement
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowConditionsAtCompanionFromReadings
import Definitions.hex_ee.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankIsotEqIsotL
import Definitions.hex_25.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodIdempotentCoeffInvEqCoeff
import Definitions.hex_fa.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixed
import Definitions.hex_ab.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityEqualityStatementStatement
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodTypesOfTypesTrue
import Definitions.hex_8d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EventuallyConstructedPointHostSizeNumerical
import Definitions.hex_1d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RealGroupInputsCombined
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.RL GlobalTheory.Fc.RL.LamLinked
set_option maxHeartbeats 2000000

theorem GlobalTheory.Fc.RL.LamLinked.isotRank_of_wit (h1 : GlobalTheory.Published.WeilRepresentationUnitaryPair) (h2 : GlobalTheory.Published.DiscreteSeriesExists)
    (h3 : GlobalTheory.Published.HarishChandraFinite) (h4 : GlobalTheory.Published.CuspRapidDecay)
    (a1 : GlobalTheory.Published.HarishChandraAnalyticity) (a2 : GlobalTheory.Published.DiscreteSeriesClassification) (a5 : GlobalTheory.Published.CuspTraceClass)
    (a6 : GlobalTheory.Published.DixmierMalliavinFactorisation) (a7 : GlobalTheory.Published.FlathFactorisation) (a8 : GlobalTheory.Published.PseudoCoefficientUpq)
    (a9 : GlobalTheory.Published.HarishChandraCharacters) (a10 : GlobalTheory.Published.LanglandsClassification) (a11 : GlobalTheory.Published.LabesseWaldspurger)
    (a12 : GlobalTheory.Published.ZelevinskyPolynomialRing) (a13 : GlobalTheory.Published.GeometricLemma) (hG : GlobalTheory.Published.GreenCuspidal)
    {𝒮 : Slots} {K : Ctx} (q : WPt 𝒮 K) (hH : Formalism.IndefR.Links.HostHyp (q.w.st q.Z).toD7)
    (hp : ∃ L : SizeData₂ (q.w.st q.Z).toD7, Nonempty (ParameterChoice' (q.w.st q.Z).toD7 L)) :
    Formalism.BasicNotions.Rows.IsotRank (q.w.st q.Z).toD7.what₂ := by sorry
