-- Prove2me | solution 1 for UpperTheory.V.ZK.hmap_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:52:44.729281+00:00
-- url     : https://prove2.me/submissions/7a13189d-e820-4389-b21e-e48c0813ddec

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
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
theorem _root_.solution {H : Type} (f : G → H) (a : G) (n : ℕ) (y : Ch A G n) :
    hmap A f (n + 1) (cone A a n y) = cone A (f a) n (hmap A f n y) := by
  refine ch_ext A (f := (hmap A f (n + 1)).comp (cone A a n)) (g := (cone A (f a) n).comp (hmap A f n)) (fun x => ?_) y
  simp only [LinearMap.comp_apply, hmap_single, cone_single]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp
end UpperTheory.V.ZK
