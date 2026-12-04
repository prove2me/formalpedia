-- Prove2me | solution 1 for UpperTheory.V.Af.Sep.of_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:01.906483+00:00
-- url     : https://prove2.me/submissions/d91612b5-916e-40bf-a51d-1dd936a586b9

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_67.hex_a3.Thm_UpperTheory_V_Af_Sep_of_injective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {G H V V' V'' : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V'']
variable {σ σ' : ℂ ≃+* ℂ} {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} {ρ'' : Representation ℂ G V''}
namespace UpperTheory.V.Af
namespace Sep
theorem _root_.solution (hρ : ρ.IsIrreducible) (f : V →ₗ[ℂ] V') (h0 : f ≠ 0) (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) :
    Sep (RingEquiv.refl ℂ) ρ ρ' := by
  refine .of_injective f hf (LinearMap.ker_eq_bot.1 ?_)
  refine (((isIrreducible_iff ρ).1 hρ).2 (LinearMap.ker f) fun g v hv => ?_).resolve_right
    fun e => h0 (LinearMap.ker_eq_top.1 e)
  rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.1 hv, map_zero]
end Sep
end UpperTheory.V.Af
