-- Prove2me | Theorems.hex_40.hex_ef.Thm_GlobalTheory_SiegelSet_Model_clauses_of_compact
-- name    : GlobalTheory.SiegelSet.Model.clauses_of_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:05.704778+00:00
-- url     : https://prove2.me/theorems/40ef9492-3b5f-5830-bbf4-bbb2fe38f256
-- title:
--   Model: clauses of compact
-- statement:
--   The Model construction uses the clauses of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCuspidalNeZero.lean#L81-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCuspidalNeZero.lean#L81-L128

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCuspidalNeZero_8aff89994d7c1409
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.SiegelSet.Model.clauses_of_compact (h : IsCMExt F E σ) (hJ : IsHermND σ J) {X Y : Matrix (Fin n) (Fin 0) E}
    (hW : IsWittFrame σ J X Y) {Ω : Set (GAd σ J)} (hΩ : IsCompact Ω) (h1 : (1 : GAd σ J) ∈ Ω)
    (hcov : ∀ g, ∃ γ ∈ ratPts σ J, ∃ s ∈ Ω, g = γ * s) :
    ∃ (K : Subgroup (GAd σ J)) (Ω : Set (GAd σ J)) (c : ℝ),
      IsCompact (K : Set (GAd σ J)) ∧ IsCompact Ω ∧ Ω ⊆ minParOne σ J X ∧ 0 < c ∧
      (∀ g, ∃ p ∈ minParOne σ J X, ∃ t a, (∀ i, 0 < t i) ∧ IsTorusElt σ J X Y t a ∧ ∃ k ∈ K, g = p * a * k) ∧
      IsClosed (siegelSet σ J X Y Ω c K) ∧
      (∀ g, ∃ γ ∈ ratPts σ J, ∃ s ∈ siegelSet σ J X Y Ω c K, g = γ * s) ∧
      (∃ C : Set (GAd σ J), IsCompact C ∧ ∀ p ∈ Ω, ∀ t ∈ cone 0 c, ∀ a, IsTorusElt σ J X Y t a → a⁻¹ * p * a ∈ C) ∧
      (∀ μ : Measure (GAd σ J), μ.IsHaarMeasure → μ (siegelSet σ J X Y Ω c K) < ⊤ ∧
        ∃ C : ℝ≥0, ∀ (f : GAd σ J → ℝ≥0∞) (h : (Fin 0 → ℝ) → ℝ≥0∞), Measurable h →
          (∀ p ∈ Ω, ∀ t ∈ cone 0 c, ∀ a, IsTorusElt σ J X Y t a → ∀ k ∈ K, f (p * a * k) ≤ h t) →
          ∫⁻ g in siegelSet σ J X Y Ω c K, f g ∂μ ≤
            C * ∫⁻ t in cone 0 c, h t * ENNReal.ofReal ((modulus F n t * ∏ i, t i)⁻¹)) ∧
      (∃ (C : ℝ≥0) (A : ℕ), ∀ g ∈ siegelSet σ J X Y Ω c K, ∀ γ ∈ ratPts σ J,
        height σ J g ≤ C * height σ J (γ * g) ^ A) ∧
      ∀ φ : GAd σ J → ℂ, IsSmoothModerate σ J φ → IsCuspidal σ J φ →
        ∀ N : ℕ, ∃ C : ℝ, ∀ g ∈ siegelSet σ J X Y Ω c K, ‖φ g‖ * (height σ J g : ℝ) ^ N ≤ C := by sorry
