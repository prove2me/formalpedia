-- Prove2me | solution 1 for UpperTheory.V.Cu.ReductionTangentLimit.rt_oneA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:19.670581+00:00
-- url     : https://prove2.me/submissions/6e1c5e5b-b10d-4a9f-8541-f426042ff447

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_97.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanFlow
import Definitions.hex_a8.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PRedTanA
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_84.hex_c9.Thm_UpperTheory_V_Ws_Fr_Ok_rt_wt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Cu
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.ReductionTangentLimit
namespace UpperTheory.V.Cu.ReductionTangentLimit
theorem _root_.solution {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] {Φ : Fr O Γ} {k : Type} [Field k] {a : O →+* k} (hok : Φ.Ok a)
    {i j : Fin 4} {s : Γ} (h : a (Φ.χ i s) = a (Φ.χ j s)) : a (Φ.rt (wt i j) s) = 1 := by
  have e : Units.map (a : O →* k) (Φ.χ i s * (Φ.χ j s)⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact Units.ext h
  have e2 : ∀ u : Oˣ, a u = (Units.map (a : O →* k) u : kˣ) := fun _ => rfl
  rw [hok.rt_wt, e2, e, Units.val_one]
end UpperTheory.V.Cu.ReductionTangentLimit
