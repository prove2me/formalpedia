-- Prove2me | solution 1 for Formalism.L2.KerInert.RepComb.aaOf_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:04:04.008079+00:00
-- url     : https://prove2.me/submissions/ae925b75-3953-4eac-a623-b7607e813de3

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Theorems.hex_99.hex_d4.Thm_Formalism_L2_KerInert_RepComb_half_smul_aaOf
import Theorems.hex_51.hex_e3.Thm_Formalism_L2_Ker_half_ne_bot
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepComb
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {a b : ℕ}
namespace Formalism.L2.KerInert.RepComb
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) : (Formalism.L2.PairingIndexBounds.F.aaOf D cc).FG := by
  obtain ⟨t₀, h₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (half_ne_bot D)
  let f : D.host.E →ₗ[𝓞 D.host.E] D.host.E := t₀ • LinearMap.id
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : t₀ • x = t₀ • y := hxy
    exact smul_right_injective D.host.E hne h1
  have h1 : IsNoetherian (𝓞 D.host.E) ↥(1 : Submodule (𝓞 D.host.E) D.host.E) :=
    isNoetherian_of_fg_of_noetherian _ (by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _)
  have h2 : ((Formalism.L2.PairingIndexBounds.F.aaOf D cc).map f).FG := isNoetherian_submodule.1 h1 _ (by
    rintro _ ⟨r, hr, rfl⟩
    exact half_smul_aaOf cc h₀ hr)
  exact Submodule.fg_of_fg_map_injective f hf h2
end Formalism.L2.KerInert.RepComb
