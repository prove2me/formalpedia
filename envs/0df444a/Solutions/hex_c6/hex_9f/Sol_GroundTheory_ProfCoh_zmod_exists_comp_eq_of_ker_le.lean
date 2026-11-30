-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmod_exists_comp_eq_of_ker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:37:40.830133+00:00
-- url     : https://prove2.me/submissions/3be527b4-572f-40fe-978d-f00d1904d774

import Mathlib
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Theorems.hex_a4.hex_ed.Thm_GroundTheory_ProfCoh_zmodToQZ_zmodOfQZ
import Theorems.hex_d4.hex_dc.Thm_GroundTheory_ProfCoh_QZ_exists_comp_eq_of_ker_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Function
variable {n : ℕ}
variable [NeZero n]
namespace GroundTheory.ProfCoh
theorem _root_.solution {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (hC : ∀ c : C, n • c = 0) (h : B →+ C) (χ : B →+ ZMod n) (hχ : h.ker ≤ χ.ker) :
    ∃ ψ : C →+ ZMod n, ψ.comp h = χ := by
  obtain ⟨ψ₀, hψ₀⟩ := QZ.exists_comp_eq_of_ker_le h ((zmodToQZ n).comp χ) fun b hb => by
    rw [AddMonoidHom.mem_ker] at hb ⊢
    rw [AddMonoidHom.comp_apply, (AddMonoidHom.mem_ker).1 (hχ hb), map_zero]
  have hψ₀' : ∀ c, n • ψ₀ c = 0 := fun c => by rw [← map_nsmul, hC, map_zero]
  refine ⟨zmodOfQZ ψ₀ hψ₀', AddMonoidHom.ext fun b => zmodToQZ_injective ?_⟩
  rw [AddMonoidHom.comp_apply, zmodToQZ_zmodOfQZ]
  exact DFunLike.congr_fun hψ₀ b
end GroundTheory.ProfCoh
