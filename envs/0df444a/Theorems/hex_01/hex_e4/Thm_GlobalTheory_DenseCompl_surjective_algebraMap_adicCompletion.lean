-- Prove2me | Theorems.hex_01.hex_e4.Thm_GlobalTheory_DenseCompl_surjective_algebraMap_adicCompletion
-- name    : GlobalTheory.DenseCompl.surjective_algebraMap_adicCompletion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:29:49.542855+00:00
-- url     : https://prove2.me/theorems/01e44c00-f12a-48f1-9532-efccf9cfc299
-- title:
--   Dense Compl: surjective algebra Map adic Completion
-- statement:
--   The Dense Compl construction uses the surjective algebra Map adic Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SurjectiveAlgebraMapAdicCompletionCompleteDvr.lean#L50-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SurjectiveAlgebraMapAdicCompletionCompleteDvr.lean#L50-L72

import Mathlib
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ba.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallLeExp
import Definitions.hex_dc.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SurjectiveAlgebraMapAdicCompletionCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
open GlobalTheory GlobalTheory.DenseCompl

theorem GlobalTheory.DenseCompl.surjective_algebraMap_adicCompletion : ∀ {W Qq : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq] (π : W)
    (hπ : Irreducible π) (hc : IsAdicComplete (Ideal.span {π}) W) (v : HeightOneSpectrum W),
    Function.Surjective (algebraMap Qq (v.adicCompletion Qq)) := by sorry
