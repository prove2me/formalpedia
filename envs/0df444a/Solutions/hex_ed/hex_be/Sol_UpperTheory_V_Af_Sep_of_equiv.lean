-- Prove2me | solution 1 for UpperTheory.V.Af.Sep.of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:37.185684+00:00
-- url     : https://prove2.me/submissions/10afe5ae-a189-4187-b2ae-9ecb374af7f9

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_67.hex_a3.Thm_UpperTheory_V_Af_Sep_of_injective
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
theorem _root_.solution (T : V ≃ₗ[ℂ] V') (hT : ∀ g v, T (ρ g v) = ρ' g (T v)) :
    Sep (RingEquiv.refl ℂ) ρ ρ' ∧ Sep (RingEquiv.refl ℂ) ρ' ρ :=
  ⟨.of_injective T.toLinearMap hT T.injective, .of_injective T.symm.toLinearMap (fun g v => T.injective (by
    change T (T.symm _) = T (ρ g (T.symm v))
    rw [hT, T.apply_symm_apply, T.apply_symm_apply])) T.symm.injective⟩
end Sep
end UpperTheory.V.Af
