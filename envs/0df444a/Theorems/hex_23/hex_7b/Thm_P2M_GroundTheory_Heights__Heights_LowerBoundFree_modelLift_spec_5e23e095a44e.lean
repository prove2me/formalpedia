-- Prove2me | Theorems.hex_23.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_modelLift_spec_5e23e095a44e
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_modelLift_spec_5e23e095a44e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:48:51.89151+00:00
-- url     : https://prove2.me/theorems/237bb681-2586-550e-8a28-1873a40e6d8e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free model Lift spec 5e23e095a44e: P2 M Ground Theory Heights  Heights Lower Bound Free model Lift spec 5e23e095a44e
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free model Lift spec 5e23e095a44e construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free model Lift spec 5e23e095a44e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ModelProjObjects.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ModelProjObjects.lean#L25-L28

import Mathlib
import Definitions.hex_2f.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
import Definitions.hex_b9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ModelProjObjects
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_modelLift_spec_5e23e095a44e (M : CxModel P e) (x : M.Xc) :
    (∀ y ∈ modelU M x, modelLift M x y ∈ mcPts P ∧ M.proj (modelLift M x y) = y) ∧
      ∀ p, M.atlas.HoloOn (modelU M x) fun y => modelLift M x y p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«modelLift_spec» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_modelLift_spec_5e23e095a44e
