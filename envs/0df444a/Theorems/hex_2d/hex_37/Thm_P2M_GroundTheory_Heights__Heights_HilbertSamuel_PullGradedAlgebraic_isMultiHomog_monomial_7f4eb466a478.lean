-- Prove2me | Theorems.hex_2d.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_isMultiHomog_monomial_7f4eb466a478
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_isMultiHomog_monomial_7f4eb466a478
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:38:29.37583+00:00
-- url     : https://prove2.me/theorems/2d37da8e-2e15-5cf0-9e05-5d789c1a1dce
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic is Multi Homog monomial 7f4eb466a478: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic is Multi Homog m
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic is Multi Homog monomial 7f4eb466a478 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic is Multi Homog monomial 7f4eb466a478 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullGradedAlgebraic.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullGradedAlgebraic.lean#L46-L51

import Mathlib
import Definitions.hex_b3.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullGradedAlgebraic
import Definitions.hex_a4.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullGradedAlgebraic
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullGradedAlgebraic
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_isMultiHomog_monomial_7f4eb466a478 {m : (Σ k, ι k) →₀ ℕ} {b : K → ℕ} (h : ∀ k, blockDeg m k = b k) :
    IsMultiHomog (monomial m (1 : ℚ)) b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullGradedAlgebraic».«isMultiHomog_monomial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_isMultiHomog_monomial_7f4eb466a478
