-- Prove2me | Theorems.hex_1d.hex_c7.Thm_GlobalTheory_ScalConj_single_conj_apply
-- name    : GlobalTheory.ScalConj.single_conj_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:32:04.027532+00:00
-- url     : https://prove2.me/theorems/1dc7b0e4-2724-42b6-8684-004c5007ed74
-- title:
--   Scal Conj: single conj apply
-- statement:
--   The Scal Conj construction uses the single conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfConjIntegralGenerators.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfConjIntegralGenerators.lean#L8-L11

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_fd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfConjIntegralGenerators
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
open GlobalTheory GlobalTheory.ScalConj

theorem GlobalTheory.ScalConj.single_conj_apply {K : Type} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) (a b i j : Fin n) :
    (A * (Matrix.single a b (1 : K) : Matrix (Fin n) (Fin n) K) * B) i j = A i a * B b j := by sorry
