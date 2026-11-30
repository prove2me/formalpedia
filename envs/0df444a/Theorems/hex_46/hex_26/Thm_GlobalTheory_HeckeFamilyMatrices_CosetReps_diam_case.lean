-- Prove2me | Theorems.hex_46.hex_26.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_diam_case
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.diam_case
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:08:07.511116+00:00
-- url     : https://prove2.me/theorems/4626f562-902a-53a2-bff5-11fc9f450f81
-- title:
--   Coset Reps: diam case
-- statement:
--   The Coset Reps construction uses the diam case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L164-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L164-L212

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.diam_case {N l q : ℕ} (hq0 : q ≠ 0) (hqN : IsUnit (q : ZMod N)) (hql : IsUnit (q : ZMod l))
    (σ : SL(2, ℤ)) (hσ : IsDiam N l (q : ZMod N) σ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = q) (ha : ((M 0 0 : ℤ) : ZMod N) = 1)
    (hc : ((M 1 0 : ℤ) : ZMod N) = 0) (hcl : ((M 1 0 : ℤ) : ZMod l) = 0)
    (hqa : (q : ℤ) ∣ M 0 0) (hqc : (q : ℤ) ∣ M 1 0) :
    ∃ γ : SL(2, ℤ), γ ∈ Lev N l ∧ M = mat γ * (mat σ * dg q 1) := by sorry
