-- Prove2me | Theorems.hex_1e.hex_95.Thm_GlobalTheory_Dec_IwKC_exists_decomp
-- name    : GlobalTheory.Dec.IwKC.exists_decomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:31:54.170054+00:00
-- url     : https://prove2.me/theorems/1e953630-9af8-435c-ae06-9436f9cc8fbe
-- title:
--   Iw KC: exists decomp
-- statement:
--   The Iw KC construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L185-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L185-L228

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.IwKC
variable {n : ℕ}

theorem GlobalTheory.Dec.IwKC.exists_decomp (ε : Fin n → Bool) {y : Matrix (Fin n) (Fin n) ℂ} (hy : y ∈ KC ε) :
    ∃ k b : Matrix (Fin n) (Fin n) ℂ, k ∈ Kset ε ∧ b ∈ KC ε ∧ IsLo b ∧ (∀ l, 0 < b l l) ∧ y = k * b := by sorry
