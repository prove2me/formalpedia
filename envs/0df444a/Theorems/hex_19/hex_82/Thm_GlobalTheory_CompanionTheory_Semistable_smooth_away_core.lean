-- Prove2me | Theorems.hex_19.hex_82.Thm_GlobalTheory_CompanionTheory_Semistable_smooth_away_core
-- name    : GlobalTheory.CompanionTheory.Semistable.smooth_away_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:58:00.503308+00:00
-- url     : https://prove2.me/theorems/1982ffaf-2f39-4c19-aca0-93b385e107cf
-- title:
--   Semistable: smooth away core
-- statement:
--   The Semistable construction uses the smooth away core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableGenericFibreLocalization.lean#L7-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableGenericFibreLocalization.lean#L7-L156

import Mathlib
import Definitions.hex_41.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableGenericFibreLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Semistable
open MvPolynomial

theorem GlobalTheory.CompanionTheory.Semistable.smooth_away_core (O : Type) [CommRing O] (ϖ : O) (σ : Type) [Finite σ] [DecidableEq σ]
    (T : Finset σ) (i0 : σ) (hi0 : i0 ∈ T) (F : Type) [Field F] [Algebra O F]
    [IsLocalization.Away ϖ F] :
    (IsLocalization.Away.map F
      (Localization.Away (algebraMap O (MvPolynomial σ O ⧸
        Ideal.span {(∏ i ∈ T, MvPolynomial.X i) - MvPolynomial.C ϖ}) ϖ))
      (algebraMap O (MvPolynomial σ O ⧸
        Ideal.span {(∏ i ∈ T, MvPolynomial.X i) - MvPolynomial.C ϖ})) ϖ).Smooth := by sorry
