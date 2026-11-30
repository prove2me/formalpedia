-- Prove2me | Theorems.hex_45.hex_b5.Thm_GlobalTheory_CompanionTheory_NormOnto_pull_iter_max
-- name    : GlobalTheory.CompanionTheory.NormOnto.pull_iter_max
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:48.481802+00:00
-- url     : https://prove2.me/theorems/45b52845-6cd8-41dc-a8f7-ebb5e8a66589
-- title:
--   Norm Onto: pull iter max
-- statement:
--   The Norm Onto construction uses the pull iter max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L88-L95

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto
variable {B : Type*} [CommRing B]

theorem GlobalTheory.CompanionTheory.NormOnto.pull_iter_max (T : RingAut B) (i : ℕ) (I : Ideal B) (hI : I.IsMaximal) :
    ((pull T)^[i] I).IsMaximal := by sorry
