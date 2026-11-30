-- Prove2me | Theorems.hex_38.hex_79.Thm_P2M_GlobalTheory_T_thetaCharOff_ne_zero_differentiable_quasiPeriodic__89af94ae486b
-- name    : P2M_GlobalTheory_T_thetaCharOff_ne_zero_differentiable_quasiPeriodic__89af94ae486b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:11:29.343511+00:00
-- url     : https://prove2.me/theorems/38794a26-6ec1-5673-b974-783bf1676e7b
-- title:
--   P2 M Global Theory T theta Char Off ne zero differentiable quasi Periodic  89af94ae486b: P2 M Global Theory T theta Char Off ne zero differentiable quasi Periodic  89af94ae486b
-- statement:
--   The P2 M Global Theory T theta Char Off ne zero differentiable quasi Periodic  89af94ae486b construction uses the P2 M Global Theory T theta Char Off ne zero differentiable quasi Periodic  89af94ae486b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaCharOffNeZeroDifferentiableQuasiPeriodicStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaCharOffNeZeroDifferentiableQuasiPeriodicStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaCharOffNeZeroDifferentiableQuasiPeriodic
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_94.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaCharOffNeZeroDifferentiableQuasiPeriodicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_thetaCharOff_ne_zero_differentiable_quasiPeriodic__89af94ae486b : ∀ (g : ℕ) (S : Finset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (c₁ c₂ : Fin g → ℂ), τ.IsSymm → (τ.map Complex.im).PosDef → (∀ k, c₁ k = 0 ∨ c₁ k = 1 / 2) → (∀ k, c₂ k = 0 ∨ c₂ k = 1 / 2) → (∀ k ∈ S, c₁ k = 0) → thetaCharOff S τ c₁ c₂ ≠ 0 ∧ Differentiable ℂ (thetaCharOff S τ c₁ c₂) ∧ ∀ m n : Fin g → ℤ, (∀ k ∈ S, n k = 0) → ∃ a : ℂ, a ≠ 0 ∧ ∀ z, thetaCharOff S τ c₁ c₂ (z + ((fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ)))) = a * Complex.exp (-(2 * Real.pi * Complex.I) * ((fun i => (n i : ℂ)) ⬝ᵥ z)) * thetaCharOff S τ c₁ c₂ z := by sorry

alias «GlobalTheory».«T».«thetaCharOff_ne_zero_differentiable_quasiPeriodic'» := P2M_GlobalTheory_T_thetaCharOff_ne_zero_differentiable_quasiPeriodic__89af94ae486b
