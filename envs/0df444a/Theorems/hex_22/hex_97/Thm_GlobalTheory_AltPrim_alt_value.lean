-- Prove2me | Theorems.hex_22.hex_97.Thm_GlobalTheory_AltPrim_alt_value
-- name    : GlobalTheory.AltPrim.alt_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:14:30.465345+00:00
-- url     : https://prove2.me/theorems/22975a72-ea97-5d88-9034-e1eb0f552f04
-- title:
--   Alt Prim: alt value
-- statement:
--   The Alt Prim construction uses the alt value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPderivDifference.lean#L182-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPderivDifference.lean#L182-L237

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_37.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapOfEqualPartialsStatement
import Definitions.hex_ed.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialPderivDifferencePrimitiveExistsStatement
import Definitions.hex_8e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPderivDifference
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap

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

theorem GlobalTheory.AltPrim.alt_value : ∀ (n : ℕ) (ψ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ), (∀ (σ : Equiv.Perm (Fin (n + 1))) (P : MvPolynomial (Fin (n + 1)) ℝ), ψ (MvPolynomial.rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P) → ∀ (σ : Equiv.Perm (Fin (n + 1))) (i i' : Fin (n + 1)), (i' : ℕ) = i + 1 → ∀ J : MvPolynomial (Fin (n + 1)) ℝ, J.IsHomogeneous (∑ j : Fin (n + 1), (j : ℕ) + 1) → MvPolynomial.pderiv i' J - MvPolynomial.pderiv i J = (∏ j : Fin (n + 1), (-MvPolynomial.X (σ j)) ^ (n - (j : ℕ))) + (∏ j : Fin (n + 1), (-MvPolynomial.X (Equiv.swap i i' (σ j))) ^ (n - (j : ℕ))) → ψ J = ((Equiv.Perm.sign σ : ℤ) : ℝ) * (2 / ((n : ℝ) + 1)) * (((σ 0 : ℕ) : ℝ) - ((Equiv.swap i i' (σ 0) : ℕ) : ℝ)) * ψ ((∑ j : Fin (n + 1), MvPolynomial.X j) * ∏ j : Fin (n + 1), (-MvPolynomial.X j) ^ (n - (j : ℕ))) := by sorry
