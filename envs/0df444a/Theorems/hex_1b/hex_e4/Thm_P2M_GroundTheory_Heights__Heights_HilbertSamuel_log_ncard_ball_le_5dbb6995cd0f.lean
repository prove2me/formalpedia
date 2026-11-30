-- Prove2me | Theorems.hex_1b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_ncard_ball_le_5dbb6995cd0f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_ncard_ball_le_5dbb6995cd0f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:09.517208+00:00
-- url     : https://prove2.me/theorems/1be4aa19-b9b9-52af-bae0-e1691a29dade
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel log ncard ball le 5dbb6995cd0f: P2 M Ground Theory Heights  Heights Hilbert Samuel log ncard ball le 5dbb6995cd0f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel log ncard ball le 5dbb6995cd0f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel log ncard ball le 5dbb6995cd0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L52-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L52-L75

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section
variable {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_ncard_ball_le_5dbb6995cd0f (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℝ} (hc : 0 ≤ c) (B : ShortLatticeBasis L c) :
    {x | x ∈ L ∧ ‖x‖ ≤ (1 : ℝ)}.Finite ∧
      Real.log ({x | x ∈ L ∧ ‖x‖ ≤ (1 : ℝ)}.ncard : ℝ) ≤
        Real.log 6 + r * Real.log (1 + r * c) - Real.log (ZLattice.covolume L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«log_ncard_ball_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_ncard_ball_le_5dbb6995cd0f
