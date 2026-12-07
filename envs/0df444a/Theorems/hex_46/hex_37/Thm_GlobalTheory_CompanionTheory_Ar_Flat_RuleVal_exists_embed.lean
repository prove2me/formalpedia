-- Prove2me | Theorems.hex_46.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleVal_exists_embed
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.RuleVal.exists_embed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:25:26.053085+00:00
-- url     : https://prove2.me/theorems/46372228-098b-56dd-bee5-4445ec9ce16a
-- title:
--   Rule Val: exists embed
-- statement:
--   The Rule Val construction uses the exists embed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsEigFrameOfFrPt.lean#L45-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsEigFrameOfFrPt.lean#L45-L88

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_b5.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsEigFrameOfFrPt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
variable (T : Formalism.L2.Pj.CDVR)

theorem GlobalTheory.CompanionTheory.Ar.Flat.RuleVal.exists_embed (hT : T.FinRes) :
    ∃ (p : Nat.Primes) (j : T.Fr →+* ℂ_[p]), ∀ a : T.Fr, ‖j a‖ ≤ 1 ↔ a ∈ (algebraMap T.V T.Fr).range := by sorry
