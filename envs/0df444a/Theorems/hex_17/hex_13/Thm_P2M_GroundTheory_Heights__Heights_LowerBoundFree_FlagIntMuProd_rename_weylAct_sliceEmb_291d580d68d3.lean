-- Prove2me | Theorems.hex_17.hex_13.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_rename_weylAct_sliceEmb_291d580d68d3
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_rename_weylAct_sliceEmb_291d580d68d3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:50:03.460487+00:00
-- url     : https://prove2.me/theorems/17137455-e912-4e9f-a5fa-3169cc1c5f7d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod rename weyl Act slice Emb 291d580d68d3: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod rename weyl Act slic
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod rename weyl Act slice Emb 291d580d68d3 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod rename weyl Act slice Emb 291d580d68d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L81-L84

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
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
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
omit [Fintype Ψ] [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_rename_weylAct_sliceEmb_291d580d68d3 (w : Ψ → Equiv.Perm (Fin N)) (τ : Ψ) (q : MvPolynomial (Fin N) ℚ) :
    rename (weylAct Ψ N w) (rename (sliceEmb τ) q) = rename (sliceEmb τ) (rename (w τ) q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«rename_weylAct_sliceEmb» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_rename_weylAct_sliceEmb_291d580d68d3
