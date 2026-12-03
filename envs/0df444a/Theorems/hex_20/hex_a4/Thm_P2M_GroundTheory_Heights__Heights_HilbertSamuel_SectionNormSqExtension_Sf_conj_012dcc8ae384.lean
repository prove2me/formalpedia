-- Prove2me | Theorems.hex_20.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_conj_012dcc8ae384
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_conj_012dcc8ae384
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T01:26:12.076481+00:00
-- url     : https://prove2.me/theorems/20a4db5a-0b95-5725-ba6a-6dbfe579f25d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension Sf conj 012dcc8ae384: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension Sf conj 012dcc8ae384
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension Sf conj 012dcc8ae384 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension Sf conj 012dcc8ae384 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L254-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L254-L257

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_conj_012dcc8ae384 {A : HermLine ι} (hconj : IsConjInvariantH A) (m : ℕ) (d : (∀ k, ι k) → K → ℕ)
    (G : (∀ k, ι k) → Fin N → MRing ι) (F : Finset (MRing ι × (K → ℕ))) (x : (Σ k, ι k) → ℂ) :
    Sf d G A m F (fun p => starRingEnd ℂ (x p)) = Sf d G A m F x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«Sf_conj» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_conj_012dcc8ae384
