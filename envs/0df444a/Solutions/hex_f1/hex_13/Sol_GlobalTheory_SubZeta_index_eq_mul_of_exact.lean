-- Prove2me | solution 1 for GlobalTheory.SubZeta.index_eq_mul_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:05:38.426936+00:00
-- url     : https://prove2.me/submissions/595b276b-0c83-42f7-a306-e5fd0e490f3d

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
namespace GlobalTheory.SubZeta
theorem _root_.solution {G A B : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    (π : G →+ A) (hπ : Function.Surjective π) (ι : B →+ G) (hι : ι.range = π.ker)
    (H : AddSubgroup G) : H.index = (H.map π).index * (H.comap ι).index := by
  have h1 : (H.map π).index = (H ⊔ π.ker).index := by
    rw [← AddSubgroup.index_comap_of_surjective (H := H.map π) hπ, AddSubgroup.comap_map_eq]
  have h2 : (H.comap ι).index = H.relIndex π.ker := by
    rw [AddSubgroup.index_comap, hι]
  rw [h1, h2, ← AddSubgroup.relIndex_sup_left, mul_comm, AddSubgroup.relIndex_mul_index le_sup_left]
end GlobalTheory.SubZeta
