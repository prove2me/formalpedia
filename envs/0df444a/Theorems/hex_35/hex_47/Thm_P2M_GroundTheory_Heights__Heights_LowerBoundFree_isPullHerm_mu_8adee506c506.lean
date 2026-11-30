-- Prove2me | Theorems.hex_35.hex_47.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isPullHerm_mu_8adee506c506
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_isPullHerm_mu_8adee506c506
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:53:38.923647+00:00
-- url     : https://prove2.me/theorems/35473dc6-52ff-40c5-86ca-2575c91a6768
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free is Pull Herm mu 8adee506c506: P2 M Ground Theory Heights  Heights Lower Bound Free is Pull Herm mu 8adee506c506
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free is Pull Herm mu 8adee506c506 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free is Pull Herm mu 8adee506c506 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L123-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L123-L138

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_7c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PfAtZero
import Definitions.hex_2a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagGrassPush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_isPullHerm_mu_8adee506c506 (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    IsPullHerm (grFlKappa Ψ N j hj hjN) (grFlV Ψ N j hj hjN)
      (fsHerm (plBlocks (Fintype.card Ψ) j (N - j)) (fun _ => -1)) (linLine Ψ N (muForm Ψ N j)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«isPullHerm_mu» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_isPullHerm_mu_8adee506c506
