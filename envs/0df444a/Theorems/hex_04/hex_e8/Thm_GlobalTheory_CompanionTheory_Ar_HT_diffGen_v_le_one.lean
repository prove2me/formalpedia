-- Prove2me | Theorems.hex_04.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_HT_diffGen_v_le_one
-- name    : GlobalTheory.CompanionTheory.Ar.HT.diffGen_v_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:04:58.55424+00:00
-- url     : https://prove2.me/theorems/04e86411-541d-4677-b6de-dfac88455354
-- title:
--   HT: diff Gen v le one
-- statement:
--   The HT construction uses the diff Gen v le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsDiffGenerator.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsDiffGenerator.lean#L10-L14

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField

theorem GlobalTheory.CompanionTheory.Ar.HT.diffGen_v_le_one {C : Type} [Field C] (v : Valuation C NNReal)
    {E : Type} [Field E] [NumberField E] (σ : E →+* C) (a : 𝓞 E) : v (σ (a : E)) ≤ 1 := by sorry
