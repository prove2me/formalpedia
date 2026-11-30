-- Prove2me | Theorems.hex_1b.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_blockDeg_add_5d24abd75d1b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_blockDeg_add_5d24abd75d1b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:38:29.346289+00:00
-- url     : https://prove2.me/theorems/1b31f650-dac2-576e-b8a1-668717a5bee8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic block Deg add 5d24abd75d1b: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic block Deg add 5d24abd75d1b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic block Deg add 5d24abd75d1b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic block Deg add 5d24abd75d1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullGradedAlgebraic.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullGradedAlgebraic.lean#L17-L19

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_blockDeg_add_5d24abd75d1b (m m' : (Σ k, ι k) →₀ ℕ) (k : K) :
    blockDeg (m + m') k = blockDeg m k + blockDeg m' k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullGradedAlgebraic».«blockDeg_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_blockDeg_add_5d24abd75d1b
