-- Prove2me | Theorems.hex_22.hex_ea.Thm_GlobalTheory_T_linearIndependent_extend_by_unit_vector
-- name    : GlobalTheory.T.linearIndependent_extend_by_unit_vector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:38:02.409569+00:00
-- url     : https://prove2.me/theorems/22ea0ed9-2b68-549a-b680-213790f542a4
-- title:
--   T: linear Independent extend by unit vector
-- statement:
--   The T construction uses the linear Independent extend by unit vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentExtendByUnitVectorStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentExtendByUnitVectorStatement.lean#L9-L10

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentExtendByUnitVector
import Mathlib
import Definitions.hex_df.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureData
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_0b.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentExtendByUnitVectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ GlobalTheory.CompanionTheory.SW.StageF GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linearIndependent_extend_by_unit_vector : ∀ (K : Type) [CommRing K] (M n : ℕ) (α : K), IsUnit α → ∀ (c : Fin n → K) (X : Fin n → Fin M → K), LinearIndependent K (vec α c X : Fin (n + 1) → Fin (M + 1) → K) ↔ LinearIndependent K X := by sorry
