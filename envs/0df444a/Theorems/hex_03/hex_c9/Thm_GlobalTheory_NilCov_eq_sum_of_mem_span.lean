-- Prove2me | Theorems.hex_03.hex_c9.Thm_GlobalTheory_NilCov_eq_sum_of_mem_span
-- name    : GlobalTheory.NilCov.eq_sum_of_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:02:07.759705+00:00
-- url     : https://prove2.me/theorems/03c9dbd4-bbfa-5c46-adbd-e3757a0ed5c5
-- title:
--   Nil Cov: eq sum of mem span
-- statement:
--   The Nil Cov construction uses the eq sum of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IpLEqZeroOfMemSpan.lean#L100-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IpLEqZeroOfMemSpan.lean#L100-L107

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.NilCov
variable {n : ℕ} {ε : Fin n → Bool}
variable {d : ℕ} {E : Fin d → Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.NilCov.eq_sum_of_mem_span
    (hE : ∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range E)) : X = ∑ i, ipL (E i) X • E i := by sorry
