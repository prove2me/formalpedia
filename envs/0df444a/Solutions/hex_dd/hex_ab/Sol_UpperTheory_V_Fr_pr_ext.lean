-- Prove2me | solution 1 for UpperTheory.V.Fr.pr_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:41:05.099298+00:00
-- url     : https://prove2.me/submissions/66b050c1-f9f8-44d3-8dcd-90026f0ab302

import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
import Definitions.hex_b3.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrExt
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] {F : Frame l k} {C₀ n : ℕ}, F.Ok C₀ → ∀ (C : Type) [CommRing C] (r r' : F.Γ →* GG n C), (∀ s, (r s).right = F.del s) → (∀ s, (r' s).right = F.del s) → (r F.c).mat = (r' F.c).mat → (∀ s : F.G0, (r s).mat = (r' s).mat) → r = r' := by
  intro l _ k _ _ F C₀ n hF C _ r r' h h' hc h0
  have key : ∀ s, (r s).mat = (r' s).mat → r s = r' s := fun s hs =>
    SemidirectProduct.ext (Units.ext hs) ((h s).trans (h' s).symm)
  refine MonoidHom.ext fun s => ?_
  rcases Int.units_eq_one_or (F.del s) with hs | hs
  · exact key s (h0 ⟨s, hs⟩)
  · have hm : s * F.c ∈ F.del.ker := by
      rw [MonoidHom.mem_ker, map_mul, hs, hF.del_c]
      simp
    have e := key _ (h0 ⟨s * F.c, hm⟩)
    rw [map_mul, map_mul, key _ hc] at e
    exact mul_right_cancel e
end UpperTheory.V.Fr
