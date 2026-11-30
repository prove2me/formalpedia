-- Prove2me | solution 1 for ReciprocityTheory.Cheb.hasSum_uphi_unit_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:36.019366+00:00
-- url     : https://prove2.me/submissions/453081a7-6d77-4ae8-82b6-2e2edcc5965b

import Definitions.hex_00.hex_1b.Def_ReciprocityTheory_Chebotarev_Ucoord
import Definitions.hex_12.hex_d8.Def_ReciprocityTheory_Chebotarev_UnitPart
import Theorems.hex_40.hex_ac.Thm_ReciprocityTheory_Cheb_uphi_torsion_smul
import Theorems.hex_f3.hex_f0.Thm_ReciprocityTheory_Cheb_ucoord_prod_fundSystem_smul
import Theorems.hex_04.hex_0f.Thm_ReciprocityTheory_Cheb_hasSum_Tent_torsion_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped Classical
open ReciprocityTheory ReciprocityTheory.Cheb
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.Cheb
theorem _root_.solution (x : mixedSpace E) (hx : mixedEmbedding.norm x ≠ 0) :
    HasSum (fun u : (𝓞 E)ˣ => uphi (u • x)) (torsionOrder E : ℝ) := by
  let e : torsion E × (Fin (rank E) → ℤ) → (𝓞 E)ˣ :=
    fun p => (p.1 : (𝓞 E)ˣ) * ∏ i, (fundSystem E i) ^ (p.2 i)
  have he : Function.Bijective e := by
    refine ⟨fun p q h => ?_, fun u => ?_⟩
    · obtain ⟨c, -, hc⟩ := exist_unique_eq_mul_prod E (e p)
      exact (hc p rfl).trans (hc q h).symm
    · obtain ⟨c, hc, -⟩ := exist_unique_eq_mul_prod E u
      exact ⟨c, hc.symm⟩
  let eq := Equiv.ofBijective e he
  rw [← eq.hasSum_iff]
  have hval : ∀ p : torsion E × (Fin (rank E) → ℤ),
      uphi (eq p • x) = (fun _ : torsion E => (1 : ℝ)) p.1 *
        (fun n : Fin (rank E) → ℤ => Tent (fun i => ucoord x i + n i)) p.2 := by
    intro p
    have h0 : eq p • x = (p.1 : (𝓞 E)ˣ) • ((∏ i, (fundSystem E i) ^ (p.2 i)) • x) := mul_smul _ _ _
    rw [h0, uphi_torsion_smul p.1.2, one_mul]
    unfold uphi
    rw [if_neg (by rwa [norm_unit_smul])]
    exact congrArg Tent (funext fun i => ucoord_prod_fundSystem_smul p.2 x hx i)
  have key : (fun u : (𝓞 E)ˣ => uphi (u • x)) ∘ eq = fun p : torsion E × (Fin (rank E) → ℤ) =>
      Tent (fun i => ucoord x i + p.2 i) := funext fun p => by rw [Function.comp_apply, hval, one_mul]
  rw [key]
  exact hasSum_Tent_torsion_prod (ucoord x)
end ReciprocityTheory.Cheb
