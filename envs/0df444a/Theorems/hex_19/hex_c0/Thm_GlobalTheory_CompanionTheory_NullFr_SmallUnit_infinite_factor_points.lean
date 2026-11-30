-- Prove2me | Theorems.hex_19.hex_c0.Thm_GlobalTheory_CompanionTheory_NullFr_SmallUnit_infinite_factor_points
-- name    : GlobalTheory.CompanionTheory.NullFr.SmallUnit.infinite_factor_points
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:36:20.908971+00:00
-- url     : https://prove2.me/theorems/19c0f47f-6c70-578d-bcfb-f3e915c72d58
-- title:
--   Small Unit: infinite factor points
-- statement:
--   The Small Unit construction uses the infinite factor points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureComplementImageEqZero.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureComplementImageEqZero.lean#L10-L17

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureComplementImageEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.SmallUnit
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]

theorem GlobalTheory.CompanionTheory.NullFr.SmallUnit.infinite_factor_points {f : A} (hf : NonDiscreteAt f) {W : Set A} (hW : W ∈ 𝓝 (0 : A)) :
    {x | x ∈ W ∧ f * x = x}.Infinite := by sorry
