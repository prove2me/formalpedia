-- Prove2me | Theorems.hex_1d.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_h_pow_smul_a7e1cfa8404a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_h_pow_smul_a7e1cfa8404a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:26:10.348208+00:00
-- url     : https://prove2.me/theorems/1da04d0a-42d8-5823-976f-9d349d6f4063
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension h pow smul a7e1cfa8404a: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension h pow smul a7e1cfa840
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension h pow smul a7e1cfa8404a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension h pow smul a7e1cfa8404a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L202-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L202-L212

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_h_pow_smul_a7e1cfa8404a (A : HermLine ι) (m : ℕ) {c : K → ℂ} (hc : ∀ k, c k ≠ 0) (x : (Σ k, ι k) → ℂ) :
    A.h (fun p => c p.1 * x p) ^ (2 * m) = wt c (fun k => 2 * ((m : ℤ) * A.a k)) * A.h x ^ (2 * m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«h_pow_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_h_pow_smul_a7e1cfa8404a
