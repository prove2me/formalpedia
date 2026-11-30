-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_mapDomain_weylAct_apply_431aabe41fd5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:20:08.460223+00:00
-- url     : https://prove2.me/submissions/4da896bf-f870-4f25-9076-3ad26a4cb466

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
import Theorems.hex_01.hex_25.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_weylAct_injective_9c35b031cf73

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
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [Fintype Ψ] [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
theorem _root_.solution (w : Ψ → Perm (Fin N)) (b : Ψ × Fin N →₀ ℕ) (τ : Ψ) (i : Fin N) :
    Finsupp.mapDomain (weylAct Ψ N w) b (τ, w τ i) = b (τ, i) :=
  Finsupp.mapDomain_apply (weylAct_injective Ψ N w) b (τ, i)
end GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
