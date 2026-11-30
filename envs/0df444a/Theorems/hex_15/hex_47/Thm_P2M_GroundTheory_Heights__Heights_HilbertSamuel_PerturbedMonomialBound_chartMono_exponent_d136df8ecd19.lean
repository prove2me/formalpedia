-- Prove2me | Theorems.hex_15.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedMonomialBound_chartMono_exponent_d136df8ecd19
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedMonomialBound_chartMono_exponent_d136df8ecd19
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:25:10.563354+00:00
-- url     : https://prove2.me/theorems/1547e5fc-8a5a-5f64-a174-75e67f18e316
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Monomial Bound chart Mono exponent d136df8ecd19: P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Monomial Bound chart Mono exp
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Monomial Bound chart Mono exponent d136df8ecd19 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Monomial Bound chart Mono exponent d136df8ecd19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturbMonomial.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturbMonomial.lean#L18-L31

import Mathlib
import Definitions.hex_51.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturbMonomial
import Definitions.hex_f9.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegAmple
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul SmallGenTwist
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PerturbedMonomialBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedMonomialBound_chartMono_exponent_d136df8ecd19 (c : ∀ k, ι k) (d : K → ℕ) :
    ∃ μ : (Σ k, ι k) →₀ ℕ, (∀ k, ∑ i, μ ⟨k, i⟩ = d k) ∧
      ∀ z : (Σ k, ι k) → ℂ, ∏ p, z p ^ μ p = ∏ k, z ⟨k, c k⟩ ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PerturbedMonomialBound».«chartMono_exponent» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedMonomialBound_chartMono_exponent_d136df8ecd19
