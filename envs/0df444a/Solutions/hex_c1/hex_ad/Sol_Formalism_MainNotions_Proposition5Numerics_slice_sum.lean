-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.slice_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T05:44:49.476402+00:00
-- url     : https://prove2.me/submissions/63aac774-8ebb-4551-9fa3-0c27bf249d7d

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
import Theorems.hex_37.hex_85.Thm_Formalism_MainNotions_Proposition5Numerics_onT_add_offT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (T : Set ι) (F : MvPolynomial (ι × Fin n) R)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution : F = ∑ M ∈ F.support.image (offT T), sliceT T F M * monomial M 1 := by
  have h1 : ∀ M ∈ F.support.image (offT T), sliceT T F M * monomial M 1 =
      ∑ mo ∈ F.support.filter (fun mo => offT T mo = M), monomial mo (F.coeff mo) := by
    intro M _
    rw [sliceT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun mo hmo => ?_
    rw [monomial_mul, mul_one, ← (Finset.mem_filter.1 hmo).2, onT_add_offT]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_fiberwise_of_maps_to (fun mo hmo => Finset.mem_image_of_mem (offT T) hmo)]
  exact F.as_sum
end Formalism.MainNotions.Proposition5Numerics
