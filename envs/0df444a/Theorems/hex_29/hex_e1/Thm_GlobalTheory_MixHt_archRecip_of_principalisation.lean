-- Prove2me | Theorems.hex_29.hex_e1.Thm_GlobalTheory_MixHt_archRecip_of_principalisation
-- name    : GlobalTheory.MixHt.archRecip_of_principalisation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:40:21.33888+00:00
-- url     : https://prove2.me/theorems/29e128f9-71c3-5e65-8f30-5d7d5a346c4e
-- title:
--   Mix Ht: arch Recip of principalisation
-- statement:
--   The Mix Ht construction uses the arch Recip of principalisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchLogNormReciprocityOfPrincipalisation.lean#L21-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchLogNormReciprocityOfPrincipalisation.lean#L21-L61

import Mathlib
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_49.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithVarietyReciprocityAtComplexEmbeddingStatement
import Definitions.hex_cd.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchLogNormIntegralEqSumEmbeddingsStatement
import Definitions.hex_ba.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedArchIntegralEqSumClosureIntegralsStatement
import Definitions.hex_64.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchLogNormReciprocityOfPrincipalisation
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.MixHt

theorem GlobalTheory.MixHt.archRecip_of_principalisation (hP : GlobalTheory.Published.Principalisation) : ArchRecip := by sorry
