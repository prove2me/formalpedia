-- Prove2me | solution 1 for UpperTheory.V.ZK.hbd_hprism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:16:34.72846+00:00
-- url     : https://prove2.me/submissions/d45e3e70-ece9-4ef4-858b-c044e144cc42

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
import Theorems.hex_88.hex_18.Thm_UpperTheory_V_ZK_hbd_cone
import Theorems.hex_d5.hex_b7.Thm_UpperTheory_V_ZK_hbd_cone_zero
import Theorems.hex_51.hex_18.Thm_UpperTheory_V_ZK_hbd_hmap
import Theorems.hex_ce.hex_b3.Thm_UpperTheory_V_ZK_hmap_cone
import Theorems.hex_97.hex_50.Thm_UpperTheory_V_ZK_hprism_zero
import Theorems.hex_e8.hex_32.Thm_UpperTheory_V_ZK_hprism_cone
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
theorem _root_.solution (f : G → G) (n : ℕ) (y : Ch A G (n + 1)) :
    hbd A G (n + 1) (hprism A f (n + 1) y) + hprism A f n (hbd A G n y) = hmap A f (n + 1) y - y := by
  induction n with
  | zero =>
    refine ch_ext A (f := (hbd A G 1).comp (hprism A f 1) + (hprism A f 0).comp (hbd A G 0))
      (g := hmap A f 1 - LinearMap.id) (fun x => ?_) y
    have hx : Finsupp.single x (1 : A) = cone A (x 0) 0 (Finsupp.single (Fin.tail x) 1) := by simp
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [hx, hprism_cone, hprism_zero, hprism_zero, map_zero, sub_zero, add_zero, hbd_cone, hbd_cone_zero, hmap_cone]
    congr 2
    simp only [hmap_single]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    refine ch_ext A (f := (hbd A G (n + 2)).comp (hprism A f (n + 2)) + (hprism A f (n + 1)).comp (hbd A G (n + 1)))
      (g := hmap A f (n + 2) - LinearMap.id) (fun x => ?_) y
    have hx : Finsupp.single x (1 : A) = cone A (x 0) (n + 1) (Finsupp.single (Fin.tail x) 1) := by simp
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [hx]
    generalize Finsupp.single (Fin.tail x) (1 : A) = y
    have h := eq_sub_of_add_eq (ih y)
    simp only [hprism_cone, map_sub, hbd_cone, hmap_cone, hbd_hmap, h]
    abel
end UpperTheory.V.ZK
