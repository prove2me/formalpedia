-- Prove2me | solution 1 for Formalism.L2.Col.rll_dual_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:13.329051+00:00
-- url     : https://prove2.me/submissions/995ed5ed-6abe-4716-881d-e4fa98e85348

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Theorems.hex_75.hex_9c.Thm_Formalism_L2_Col_rll_mem_dLat
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_60.hex_eb.Thm_Formalism_L2_Col_rll_baseLb_eq
import Theorems.hex_e6.hex_08.Thm_Formalism_L2_Col_rll_star_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E] [StarRing E] (n : ℕ) [NeZero n] (ST : Finset (Pl E))
variable {ST} {π : 𝓞 E}
namespace Formalism.L2.Col
theorem _root_.solution (h : BasePi ST π) (y : Fin n → E) :
    (∀ x ∈ baseLb E n ST, hStd E n x y ∈ intOE E) ↔ y ∈ rll_dLat n (star (algebraMap (𝓞 E) E π)) := by
  have hH : ∀ x y : Fin n → E, hStd E n x y = ∑ i, star (x i) * y i := fun _ _ => rfl
  have hI : ∀ a : E, a ∈ intOE E ↔ ∃ r : 𝓞 E, algebraMap (𝓞 E) E r = a := fun a => Iff.rfl
  have hs := h.star_ne_zero
  have hsingle : ∀ (i : Fin n) (e : E), (Pi.single i e : Fin n → E) ∈ baseLb E n ST →
      hStd E n (Pi.single i e) y = star e * y i := by
    intro i e _
    rw [hH, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, star_zero, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [rll_mem_dLat]
  constructor
  · intro H
    constructor
    · intro i hi
      have hm : (Pi.single i 1 : Fin n → E) ∈ baseLb E n ST := by
        rw [rll_baseLb_eq n h, rll_mem_dLat]
        refine ⟨fun j _ => ?_, ?_⟩
        · rcases eq_or_ne j i with rfl | hj
          · rw [Pi.single_eq_same]; exact one_mem _
          · rw [Pi.single_eq_of_ne hj]; exact zero_mem _
        · rw [Pi.single_eq_of_ne (fun e => hi e.symm), mul_zero]; exact zero_mem _
      have := H _ hm
      rwa [hsingle i 1 hm, star_one, one_mul] at this
    · have hm : (Pi.single (lastIdx n) (algebraMap (𝓞 E) E π) : Fin n → E) ∈ baseLb E n ST := by
        rw [rll_baseLb_eq n h, rll_mem_dLat]
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [Pi.single_eq_of_ne hj]; exact zero_mem _
        · rw [Pi.single_eq_same, inv_mul_cancel₀ h.coe_ne_zero]; exact one_mem _
      have := H _ hm
      rwa [hsingle _ _ hm] at this
  · rintro ⟨h1, h2⟩ x hx
    rw [rll_baseLb_eq n h, rll_mem_dLat] at hx
    rw [hH]
    refine sum_mem fun i _ => ?_
    by_cases hi : i = lastIdx n
    · subst hi
      have e : star (x (lastIdx n)) * y (lastIdx n) =
          star ((algebraMap (𝓞 E) E π)⁻¹ * x (lastIdx n)) * (star (algebraMap (𝓞 E) E π) * y (lastIdx n)) := by
        rw [star_mul', star_inv₀, mul_mul_mul_comm, inv_mul_cancel₀ hs, one_mul]
      rw [e]
      exact mul_mem (rll_star_mem hx.2) h2
    · exact mul_mem (rll_star_mem (hx.1 i hi)) (h1 i hi)
end Formalism.L2.Col
