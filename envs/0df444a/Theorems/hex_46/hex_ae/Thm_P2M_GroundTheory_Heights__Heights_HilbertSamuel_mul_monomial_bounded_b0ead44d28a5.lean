-- Prove2me | Theorems.hex_46.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_monomial_bounded_b0ead44d28a5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_monomial_bounded_b0ead44d28a5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:42.949161+00:00
-- url     : https://prove2.me/theorems/46ae3f08-604a-5ed8-a943-3e13c66efcb2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mul monomial bounded b0ead44d28a5: P2 M Ground Theory Heights  Heights Hilbert Samuel mul monomial bounded b0ead44d28a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mul monomial bounded b0ead44d28a5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mul monomial bounded b0ead44d28a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsCoordNeZero.lean#L42-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsCoordNeZero.lean#L42-L80

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_b8.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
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
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_monomial_bounded_b0ead44d28a5 (hMul : SectionBoundedMul.Statement) {y : (Σ k, ι k) → Ω} {A : HermLine ι} {q : ℕ}
    {w : Fin q → Ω} (hw : ∀ j, w j ∈ chartLat y A.a 1)
    (hsmall : ∀ j, IsSmallH (mCoordIdeal y) y A 1 (w j)) {x : Ω} {n : ℕ} {C : ℝ}
    (hx : x ∈ chartLat y A.a n) (hb : IsBoundedH (mCoordIdeal y) y A n C x) (μ : Fin q → ℕ) :
    x * ∏ j, w j ^ μ j ∈ chartLat y A.a (n + ∑ j, μ j) ∧
      IsBoundedH (mCoordIdeal y) y A (n + ∑ j, μ j) C (x * ∏ j, w j ^ μ j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«mul_monomial_bounded» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_monomial_bounded_b0ead44d28a5
