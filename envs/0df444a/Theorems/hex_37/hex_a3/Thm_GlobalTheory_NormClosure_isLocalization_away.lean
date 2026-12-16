-- Prove2me | Theorems.hex_37.hex_a3.Thm_GlobalTheory_NormClosure_isLocalization_away
-- name    : GlobalTheory.NormClosure.isLocalization_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:23:18.95014+00:00
-- url     : https://prove2.me/theorems/37a34ee5-2806-58b5-9f72-224c6d90bb94
-- title:
--   Norm Closure: is Localization away
-- statement:
--   The Norm Closure construction uses the is Localization away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormalClosure.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormalClosure.lean#L13-L25

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_89.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverCompFinite
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_88.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalClosure
import Theorems.hex_82.hex_43.Thm_GlobalTheory_DvrModel_isLocalization_away
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_GlobalModel_isLocalization_away
import Theorems.hex_86.hex_63.Thm_Reformulated_AutPerF_BdR_isLocalization_away

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.NormClosure

theorem GlobalTheory.NormClosure.isLocalization_away {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
    [Algebra O K] [IsFractionRing O K] {ϖ : O} (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ K := by sorry
