-- Prove2me | Theorems.hex_20.hex_c4.Thm_GlobalTheory_AltPrim_alt_X_mul_eq_zero
-- name    : GlobalTheory.AltPrim.alt_X_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:02:49.246339+00:00
-- url     : https://prove2.me/theorems/20c4a3f6-8733-5f87-9189-bbbec5fd64e4
-- title:
--   Alt Prim: alt X mul eq zero
-- statement:
--   The Alt Prim construction uses the alt X mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPderivDifference.lean#L57-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPderivDifference.lean#L57-L80

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_37.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapOfEqualPartialsStatement
import Definitions.hex_ed.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialPderivDifferencePrimitiveExistsStatement
import Definitions.hex_8e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPderivDifference
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AltPrim

theorem GlobalTheory.AltPrim.alt_X_mul_eq_zero (n : ℕ) (ψ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ)
    (hψ : ∀ (σ : Equiv.Perm (Fin (n + 1))) (P : MvPolynomial (Fin (n + 1)) ℝ),
      ψ (MvPolynomial.rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P)
    (τ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) (hk : k ≠ τ 0) :
    ψ (X k * ∏ j : Fin (n + 1), (-X (τ j)) ^ (n - (j : ℕ))) = 0 := by sorry
