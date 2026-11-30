-- Prove2me | Theorems.hex_28.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sliceEmb_injective_ff4bd7d8e41a
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sliceEmb_injective_ff4bd7d8e41a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:49:58.269441+00:00
-- url     : https://prove2.me/theorems/28a239e7-905c-5319-b23f-c54cca0d4d1e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod slice Emb injective ff4bd7d8e41a: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod slice Emb injective ff4bd7
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod slice Emb injective ff4bd7d8e41a construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod slice Emb injective ff4bd7d8e41a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L18-L20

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sliceEmb_injective_ff4bd7d8e41a (τ : Ψ) : Function.Injective (sliceEmb (N := N) τ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«sliceEmb_injective» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sliceEmb_injective_ff4bd7d8e41a
