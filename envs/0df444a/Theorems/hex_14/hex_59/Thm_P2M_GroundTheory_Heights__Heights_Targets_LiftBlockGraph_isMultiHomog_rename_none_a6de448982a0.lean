-- Prove2me | Theorems.hex_14.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_isMultiHomog_rename_none_a6de448982a0
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_isMultiHomog_rename_none_a6de448982a0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:41.864083+00:00
-- url     : https://prove2.me/theorems/14592ac6-63e1-5ff5-a5f3-314866544941
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Graph is Multi Homog rename none a6de448982a0: P2 M Ground Theory Heights  Heights Targets Lift Block Graph is Multi Homog rename none a6de448982
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Graph is Multi Homog rename none a6de448982a0 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Graph is Multi Homog rename none a6de448982a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L87-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L87-L124

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_68.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockGraph
variable {K : Type} {ι : K → Type} {Ω : Type} [Field Ω]
variable [CharZero Ω] [Fintype K] [∀ k, Fintype (ι k)]
omit [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_isMultiHomog_rename_none_a6de448982a0 [DecidableEq K] {ι' : Type} [Fintype ι'] {g : MRing (fun _ : Unit => ι')} {e : Unit → ℕ}
    (hg : IsMultiHomog g e) :
    IsMultiHomog (rename (fun p : Σ _ : Unit, ι' =>
      (⟨none, Fintype.equivFin ι' p.2⟩ : Σ k, addIdx ι (Fintype.card ι') k)) g)
      (blockDeg (none : Option K) (e ())) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockGraph».«isMultiHomog_rename_none» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_isMultiHomog_rename_none_a6de448982a0
