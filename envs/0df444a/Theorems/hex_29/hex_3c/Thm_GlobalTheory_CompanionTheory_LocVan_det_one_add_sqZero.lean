-- Prove2me | Theorems.hex_29.hex_3c.Thm_GlobalTheory_CompanionTheory_LocVan_det_one_add_sqZero
-- name    : GlobalTheory.CompanionTheory.LocVan.det_one_add_sqZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:08.171192+00:00
-- url     : https://prove2.me/theorems/293cd54d-98d9-5902-af3a-ea1a64a63bcf
-- title:
--   Loc Van: det one add sq Zero
-- statement:
--   The Loc Van construction uses the det one add sq Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilradicalTranslationMeasurePreserving.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilradicalTranslationMeasurePreserving.lean#L9-L19

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_8e.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalTranslationMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan

theorem GlobalTheory.CompanionTheory.LocVan.det_one_add_sqZero {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (M : E →ₗ[ℝ] E) (hM : M * M = 0) : LinearMap.det (1 + M) = 1 := by sorry
