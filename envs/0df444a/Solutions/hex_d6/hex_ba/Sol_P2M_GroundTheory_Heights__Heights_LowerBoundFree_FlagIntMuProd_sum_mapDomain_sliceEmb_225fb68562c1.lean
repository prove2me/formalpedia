-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sum_mapDomain_sliceEmb_225fb68562c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:20:43.929966+00:00
-- url     : https://prove2.me/submissions/5686d68a-4984-4a77-b6b8-f5a58b6ff885

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
import Theorems.hex_28.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sliceEmb_injective_ff4bd7d8e41a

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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
theorem _root_.solution (A : Ψ → (Fin N →₀ ℕ)) :
    ∑ τ, Finsupp.mapDomain (sliceEmb τ) (A τ) = glue A := by
  ext ⟨σ, i⟩
  rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single σ]
  · rw [show ((σ, i) : Ψ × Fin N) = sliceEmb σ i from rfl, Finsupp.mapDomain_apply (sliceEmb_injective σ)]
    rfl
  · intro τ _ hτ
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨a, ha⟩
    exact hτ (congrArg Prod.fst ha)
  · intro h
    exact absurd (Finset.mem_univ σ) h
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
