-- Prove2me | Theorems.hex_1f.hex_53.Thm_GlobalTheory_CompanionTheory_Centraliser_charpoly_dvd_of_aeval_eq_zero
-- name    : GlobalTheory.CompanionTheory.Centraliser.charpoly_dvd_of_aeval_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:14:00.298864+00:00
-- url     : https://prove2.me/theorems/1f53c641-8176-5dac-8e4e-c077aa5b0f6f
-- title:
--   Centraliser: charpoly dvd of aeval eq zero
-- statement:
--   The Centraliser construction uses the charpoly dvd of aeval eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparableNormCommuting.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparableNormCommuting.lean#L15-L21

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_a1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqPowOfIrreducible
import Definitions.hex_56.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparableNormCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Centraliser
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Centraliser.charpoly_dvd_of_aeval_eq_zero (γ : Matrix (Fin n) (Fin n) K)
    (hs : γ.charpoly.Separable) {p : K[X]} (hp : aeval γ p = 0) : γ.charpoly ∣ p := by sorry
