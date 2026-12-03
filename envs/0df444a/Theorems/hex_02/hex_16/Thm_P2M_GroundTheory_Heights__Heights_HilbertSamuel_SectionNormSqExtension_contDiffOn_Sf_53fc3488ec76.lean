-- Prove2me | Theorems.hex_02.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_Sf_53fc3488ec76
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_Sf_53fc3488ec76
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T01:26:08.957422+00:00
-- url     : https://prove2.me/theorems/0216ab04-2847-5841-9f69-39d81a793ff1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff On Sf 53fc3488ec76: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff On Sf
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff On Sf 53fc3488ec76 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff On Sf 53fc3488ec76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L118-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L118-L131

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
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {v : Fin N → Ω}
  {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι} {F : Finset (MRing ι × (K → ℕ))}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_Sf_53fc3488ec76 (hsm : IsSmoothHerm A) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Sf d G A m F) (blockNZ ι) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«contDiffOn_Sf» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_Sf_53fc3488ec76
