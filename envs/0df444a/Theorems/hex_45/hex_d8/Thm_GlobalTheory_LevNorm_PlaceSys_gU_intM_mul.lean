-- Prove2me | Theorems.hex_45.hex_d8.Thm_GlobalTheory_LevNorm_PlaceSys_gU_intM_mul
-- name    : GlobalTheory.LevNorm.PlaceSys.gU_intM_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:13:26.2389+00:00
-- url     : https://prove2.me/theorems/45d89f67-03f0-57b9-be7e-5428a9aeee89
-- title:
--   Place Sys: g U int M mul
-- statement:
--   The Place Sys construction uses the g U int M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryScalarMulIntegralLocalToGlobal.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryScalarMulIntegralLocalToGlobal.lean#L10-L12

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.LevNorm GlobalTheory.LevNorm.PlaceSys

theorem GlobalTheory.LevNorm.PlaceSys.gU_intM_mul {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} {M N : Matrix (Fin n) (Fin n) K}
    (hM : ∀ i j, M i j ∈ O) (hN : ∀ i j, N i j ∈ O) : ∀ i j, (M * N) i j ∈ O := by sorry
