-- Prove2me | Theorems.hex_0a.hex_5a.Thm_GlobalTheory_VDiv_dieu_unifDiag_F_zero
-- name    : GlobalTheory.VDiv.dieu_unifDiag_F_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:52.797663+00:00
-- url     : https://prove2.me/theorems/0a5af4b0-bddb-4f07-beab-0b7f02c1ee4b
-- title:
--   VDiv: dieu unif Diag F zero
-- statement:
--   The VDiv construction uses the dieu unif Diag F zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L329-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L329-L337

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

theorem GlobalTheory.VDiv.dieu_unifDiag_F_zero (σ : R ≃+* R) {ϖ : R} (hϖ : σ ϖ = ϖ) :
    (dieu σ hϖ ⟨unifDiag ϖ, unifDiag_mem ϖ⟩).F (Pi.single (0 : Fin n) (1 : R)) = ϖ • Pi.single (0 : Fin n) (1 : R) := by sorry
