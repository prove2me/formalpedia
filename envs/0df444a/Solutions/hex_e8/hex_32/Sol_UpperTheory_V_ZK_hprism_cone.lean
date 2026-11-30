-- Prove2me | solution 1 for UpperTheory.V.ZK.hprism_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:10.672002+00:00
-- url     : https://prove2.me/submissions/8f703ca3-ec4e-49fd-90d7-f97cb1471003

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
import Theorems.hex_6e.hex_72.Thm_UpperTheory_V_ZK_hprism_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.ZK.cone_single
attribute [local simp] UpperTheory.V.ZK.hmap_single

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
namespace UpperTheory.V.ZK
theorem _root_.solution (f : G → G) (a : G) (n : ℕ) (y : Ch A G n) :
    hprism A f (n + 1) (cone A a n y) =
      cone A a (n + 1) (cone A (f a) n (hmap A f n y)) - cone A a (n + 1) (hprism A f n y) := by
  refine ch_ext A (f := (hprism A f (n + 1)).comp (cone A a n))
    (g := (cone A a (n + 1)).comp ((cone A (f a) n).comp (hmap A f n)) - (cone A a (n + 1)).comp (hprism A f n))
    (fun x => ?_) y
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, cone_single, hmap_single, hprism_single, one_smul, map_sum,
    map_smul]
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [pv]
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp [pv]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    congr 3
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [pv]
end UpperTheory.V.ZK
