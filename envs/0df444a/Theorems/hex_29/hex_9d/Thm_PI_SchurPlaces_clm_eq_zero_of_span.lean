-- Prove2me | Theorems.hex_29.hex_9d.Thm_PI_SchurPlaces_clm_eq_zero_of_span
-- name    : PI.SchurPlaces.clm_eq_zero_of_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:46:17.413879+00:00
-- url     : https://prove2.me/theorems/299d4a60-e8e7-57a6-b6b1-5a0e894796e3
-- title:
--   Schur Places: clm eq zero of span
-- statement:
--   The Schur Places construction uses the clm eq zero of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ClmEqZeroOfSpan.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ClmEqZeroOfSpan.lean#L71-L77

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Matrix Formalism.MainNotions.S
open PI PI.SchurPlaces

theorem PI.SchurPlaces.clm_eq_zero_of_span {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W']
    [InnerProductSpace ℂ W'] {S : Set W'} (hS : Submodule.span ℂ S = ⊤) (P : W' →L[ℂ] W) (h : ∀ w ∈ S, P w = 0) :
    P = 0 := by sorry
