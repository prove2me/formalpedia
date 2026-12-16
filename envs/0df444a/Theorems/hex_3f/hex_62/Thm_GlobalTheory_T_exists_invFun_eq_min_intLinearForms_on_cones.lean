-- Prove2me | Theorems.hex_3f.hex_62.Thm_GlobalTheory_T_exists_invFun_eq_min_intLinearForms_on_cones
-- name    : GlobalTheory.T.exists_invFun_eq_min_intLinearForms_on_cones
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:01:40.078052+00:00
-- url     : https://prove2.me/theorems/3f62f811-33cc-5504-9d91-22e97bac867f
-- title:
--   T: exists inv Fun eq min int Linear Forms on cones
-- statement:
--   The T construction uses the exists inv Fun eq min int Linear Forms on cones property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvFunEqMinIntLinearFormsOnConesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvFunEqMinIntLinearFormsOnConesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvFunEqMinIntLinearFormsOnCones
import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_f6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvFunEqMinIntLinearFormsOnConesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PolFan GlobalTheory.LocM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_invFun_eq_min_intLinearForms_on_cones : ∀ (O : Type) [CommRing O] (bar : O → O) (φ : InvFun O) (Y : Type) [AddCommGroup Y] [Module O Y] [Module.Finite O Y] (p : ℕ) (m : Fin p → ℕ) (γ : ∀ i, Fin (m i) → LinearMap.BilinForm ℤ Y), (∀ i, IsCone bar φ (γ i)) → ∃ (Nℓ : ℕ) (ℓ : Fin p → LinearMap.BilinForm ℤ Y →ₗ[ℤ] ℤ), 0 < Nℓ ∧ ∀ b' ∈ balForms bar Y, (∀ x, 0 ≤ b' x x) → (∃ (i : Fin p) (k : ℕ) (cf : Fin (m i) → ℕ), 0 < k ∧ k • b' = ∑ j, cf j • γ i j) → (∀ i, (Nℓ : ℝ) * φ.evalZ b' ≤ ℓ i b') ∧ ∃ i, (Nℓ : ℝ) * φ.evalZ b' = ℓ i b' := by sorry
