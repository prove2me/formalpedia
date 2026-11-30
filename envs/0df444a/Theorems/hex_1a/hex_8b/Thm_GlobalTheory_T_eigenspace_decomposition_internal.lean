-- Prove2me | Theorems.hex_1a.hex_8b.Thm_GlobalTheory_T_eigenspace_decomposition_internal
-- name    : GlobalTheory.T.eigenspace_decomposition_internal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:40:14.979064+00:00
-- url     : https://prove2.me/theorems/1a8b9eff-d31a-5579-8465-8baa6c3fa2ec
-- title:
--   T: eigenspace decomposition internal
-- statement:
--   The T construction uses the eigenspace decomposition internal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenspaceDecompositionInternalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenspaceDecompositionInternalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f7.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternal
import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eigenspace_decomposition_internal : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (E : Type) [AddCommGroup E] [Module Ω E] (F : Type) [Field F] [NumberField F] (ρ : NumberField.RingOfIntegers F →+* Module.End Ω E) (I : Type) [Fintype I] [DecidableEq I] (σ : I → (NumberField.RingOfIntegers F →+* Ω)), Function.Injective σ → Fintype.card I = Module.finrank ℚ F → DirectSum.IsInternal fun s => eigSp ρ (σ s) := by sorry
