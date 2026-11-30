-- Prove2me | Theorems.hex_0a.hex_b4.Thm_GlobalTheory_MaxCusp_maximalCusps
-- name    : GlobalTheory.MaxCusp.maximalCusps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:45:14.672136+00:00
-- url     : https://prove2.me/theorems/0ab44f73-39d4-542d-8591-b2f0f1c4758e
-- title:
--   Max Cusp: maximal Cusps
-- statement:
--   The Max Cusp construction uses the maximal Cusps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L370-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L370-L387

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : DataX E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (hP : X.IsSec la P)
  (hχ : ∀ γ ∈ X.Γ, (∀ v ∈ X.Λ, ∃ y ∈ X.Λ,
    Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) v - v = (X.g : E) • y) → X.χ la γ = 1)
include hP hχ

theorem GlobalTheory.MaxCusp.maximalCusps :
    (∀ ξ, X.IsIso ξ → ∃ (d : ℕ) (u : Fin d → Fin r → E), IsMaximal X.toData u ∧
      ξ ∈ Submodule.span E (Set.range u)) ∧
    (∀ c : ℝ, (∀ ξ, X.IsIso ξ → ∀ ν : X.Ψ → ℝ, ∑ τ, ν τ ≤ c → ∀ x ∈ X.dom, X.fj la ξ ν P x = 0) ↔
      ∀ (d : ℕ) (u : Fin d → Fin r → E), IsMaximal X.toData u →
        ∀ χ, IsHerm χ → IsFreqZ X.toData X.g χ →
          (∃ a : Fin d → E, ∑ i, a i • u i ∈ X.Λ ∧ ∑ i, a i • u i ≠ 0 ∧
            ∑ τ, (chiAt X.toData χ (embC X.toData a) τ).re ≤ c) →
          ∀ x ∈ X.dom, fz X.toData u X.g χ P x = 0) ∧
    (∃ (d : ℕ) (u : Fin d → Fin r → E), IsMaximal X.toData u) ∧
    ∀ (d : ℕ) (u : Fin d → Fin r → E), IsMaximal X.toData u →
      ((∀ x ∈ X.dom, P x = 0) ↔
        ∀ χ, IsHerm χ → IsFreqZ X.toData X.g χ → ∀ x ∈ X.dom, fz X.toData u X.g χ P x = 0) := by sorry
