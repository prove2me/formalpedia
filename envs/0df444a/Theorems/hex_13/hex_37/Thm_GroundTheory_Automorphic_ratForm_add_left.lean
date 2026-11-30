-- Prove2me | Theorems.hex_13.hex_37.Thm_GroundTheory_Automorphic_ratForm_add_left
-- name    : GroundTheory.Automorphic.ratForm_add_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:45:20.110211+00:00
-- url     : https://prove2.me/theorems/13373d90-6aea-5fc7-a06d-6bdaf6ae86c3
-- title:
--   Automorphic: rat Form add left
-- statement:
--   The Automorphic construction uses the rat Form add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L98-L100

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_e8.hex_0a.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_GramReduction
import Definitions.hex_25.hex_ff.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_IsIntegralVecCoordsOfRatCoordsSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
omit [DecidableEq ι]

theorem GroundTheory.Automorphic.ratForm_add_left (θ : K) (x x' y : ι → K ⊗[K] E) :
    ratForm H θ (x + x') y = ratForm H θ x y + ratForm H θ x' y := by sorry
