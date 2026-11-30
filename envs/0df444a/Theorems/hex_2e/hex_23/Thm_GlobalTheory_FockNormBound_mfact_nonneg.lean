-- Prove2me | Theorems.hex_2e.hex_23.Thm_GlobalTheory_FockNormBound_mfact_nonneg
-- name    : GlobalTheory.FockNormBound.mfact_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:28:57.729406+00:00
-- url     : https://prove2.me/theorems/2e238c8f-ccb9-52d2-8ce7-2b4262228344
-- title:
--   Fock Norm Bound: mfact nonneg
-- statement:
--   The Fock Norm Bound construction uses the mfact nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockNormBoundsMulXPderiv.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockNormBoundsMulXPderiv.lean#L20-L21

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_35.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockNormBoundsMulXPderiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockNormBound

theorem GlobalTheory.FockNormBound.mfact_nonneg {σ : Type} (α : σ →₀ ℕ) : 0 ≤ mfact α := by sorry
