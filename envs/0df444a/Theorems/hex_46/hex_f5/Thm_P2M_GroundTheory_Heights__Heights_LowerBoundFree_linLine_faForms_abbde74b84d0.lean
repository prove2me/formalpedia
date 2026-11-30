-- Prove2me | Theorems.hex_46.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_linLine_faForms_abbde74b84d0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_linLine_faForms_abbde74b84d0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:53:46.905425+00:00
-- url     : https://prove2.me/theorems/46f5211d-be20-5cc9-ac19-94b6dae065ba
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free lin Line fa Forms abbde74b84d0: P2 M Ground Theory Heights  Heights Lower Bound Free lin Line fa Forms abbde74b84d0
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free lin Line fa Forms abbde74b84d0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free lin Line fa Forms abbde74b84d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L192-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L192-L198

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
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_linLine_faForms_abbde74b84d0 :
    (fun i => linLine Ψ N (faForms Ψ N j i)) =
      Fin.append (fun _ : Fin (dimN Ψ N j + 1) => linLine Ψ N (muForm Ψ N j)) (vandLine Ψ N j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«linLine_faForms» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_linLine_faForms_abbde74b84d0
