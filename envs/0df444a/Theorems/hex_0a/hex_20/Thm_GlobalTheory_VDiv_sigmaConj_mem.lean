-- Prove2me | Theorems.hex_0a.hex_20.Thm_GlobalTheory_VDiv_sigmaConj_mem
-- name    : GlobalTheory.VDiv.sigmaConj_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:58.481525+00:00
-- url     : https://prove2.me/theorems/0a2015fe-656a-490a-8321-23e66764d559
-- title:
--   VDiv: sigma Conj mem
-- statement:
--   The VDiv construction uses the sigma Conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L196-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L196-L199

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable {R : Type} [CommRing R] {n : ℕ} [NeZero n]

theorem GlobalTheory.VDiv.sigmaConj_mem (σ : R ≃+* R) (g : GL (Fin n) R) {ϖ : R} {β : Matrix (Fin n) (Fin n) R}
    (hβ : β ∈ BsetInt n ϖ) : sigmaConj σ g β ∈ BsetInt n ϖ := by sorry
