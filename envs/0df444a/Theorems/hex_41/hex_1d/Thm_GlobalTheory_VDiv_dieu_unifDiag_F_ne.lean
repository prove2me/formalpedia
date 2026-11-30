-- Prove2me | Theorems.hex_41.hex_1d.Thm_GlobalTheory_VDiv_dieu_unifDiag_F_ne
-- name    : GlobalTheory.VDiv.dieu_unifDiag_F_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:45:49.470384+00:00
-- url     : https://prove2.me/theorems/411d4578-eadc-4c42-9b3b-f6660ad3bdda
-- title:
--   VDiv: dieu unif Diag F ne
-- statement:
--   The VDiv construction uses the dieu unif Diag F ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L339-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L339-L346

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
variable (R : Type) [CommRing R]
attribute [instance] RelDieudonne.addCommGroup RelDieudonne.module RelDieudonne.free
  RelDieudonne.finite
variable {R}
variable {n : ℕ}
variable [NeZero n]

theorem GlobalTheory.VDiv.dieu_unifDiag_F_ne (σ : R ≃+* R) {ϖ : R} (hϖ : σ ϖ = ϖ) {i : Fin n} (hi : i ≠ 0) :
    (dieu σ hϖ ⟨unifDiag ϖ, unifDiag_mem ϖ⟩).F (Pi.single i (1 : R)) = Pi.single i (1 : R) := by sorry
