-- Prove2me | Theorems.hex_34.hex_20.Thm_GlobalTheory_CompanionTheory_UnrCM_nontrivial_infinitePlace_of_forall_isUnramifiedAt
-- name    : GlobalTheory.CompanionTheory.UnrCM.nontrivial_infinitePlace_of_forall_isUnramifiedAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:38:17.849826+00:00
-- url     : https://prove2.me/theorems/34208bc1-95cf-57e7-90f2-6d276cfa218b
-- title:
--   Unr CM: nontrivial infinite Place of forall is Unramified At
-- statement:
--   The Unr CM construction uses the nontrivial infinite Place of forall is Unramified At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NontrivialInfinitePlaceOfUnramified.lean#L29-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NontrivialInfinitePlaceOfUnramified.lean#L29-L47

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_16.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialInfinitePlaceOfUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnrCM

theorem GlobalTheory.CompanionTheory.UnrCM.nontrivial_infinitePlace_of_forall_isUnramifiedAt (E : Type) [Field E] [NumberField E] [IsCMField E]
    (hU : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) :
    Nontrivial (InfinitePlace E) := by sorry
