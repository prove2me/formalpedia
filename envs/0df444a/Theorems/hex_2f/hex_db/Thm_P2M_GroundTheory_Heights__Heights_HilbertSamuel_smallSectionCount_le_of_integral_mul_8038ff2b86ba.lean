-- Prove2me | Theorems.hex_2f.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_smallSectionCount_le_of_integral_mul_8038ff2b86ba
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_smallSectionCount_le_of_integral_mul_8038ff2b86ba
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:49:03.065555+00:00
-- url     : https://prove2.me/theorems/2fdb1f54-169e-567b-b267-c7dd393b038c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel small Section Count le of integral mul 8038ff2b86ba: P2 M Ground Theory Heights  Heights Hilbert Samuel small Section Count le of integral mul 8038ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel small Section Count le of integral mul 8038ff2b86ba construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel small Section Count le of integral mul 8038ff2b86ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfIntegralMul.lean#L134-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfIntegralMul.lean#L134-L158

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_4a.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUnitApprox
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_13.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistMetric
import Definitions.hex_54.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfIntegralMul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter NumberField Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_smallSectionCount_le_of_integral_mul_8038ff2b86ba {F : Type} [Field F] [Algebra F Ω] {y : (Σ k, ι k) → Ω} {A A' : HermLine ι}
    (ha : A'.a = A.a) {τ : ℕ}
    (hfin : {s : chartLatNm y A'.a τ | IsSmallH (mCoordIdeal y) y A' τ (s : Ω)}.Finite)
    {θ : F} (hθ : IsIntegral ℤ θ) (hθ0 : θ ≠ 0)
    (hmul : ∀ s : Ω, IsSmallH (mCoordIdeal y) y A τ s →
      IsSmallH (mCoordIdeal y) y A' τ (algebraMap F Ω θ * s)) :
    smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLatNm y A.a) τ ≤
      smallSectionCount (IsSmallH (mCoordIdeal y) y A') (chartLatNm y A'.a) τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«smallSectionCount_le_of_integral_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_smallSectionCount_le_of_integral_mul_8038ff2b86ba
