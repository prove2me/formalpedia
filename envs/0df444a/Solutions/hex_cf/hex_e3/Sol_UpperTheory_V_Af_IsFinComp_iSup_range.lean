-- Prove2me | solution 1 for UpperTheory.V.Af.IsFinComp.iSup_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:38:46.67751+00:00
-- url     : https://prove2.me/submissions/312f7828-488f-4c41-be95-4f23291009c7

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_15.hex_f9.Thm_UpperTheory_V_Af_Sep_trans
import Theorems.hex_1d.hex_64.Thm_UpperTheory_V_Af_act_fin_comm
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace UpperTheory.V.Af
namespace IsFinComp
theorem _root_.solution {π : CuspSub E a} {τ : SmIrr (GL (Fin a) (Af E))} (h : IsFinComp π τ) :
    ⨆ f : {f : τ.V →ₗ[ℂ] π.V // ∀ g v, f (τ.ρ g v) = π.finPart g (f v)}, LinearMap.range f.1 = ⊤ := by
  obtain ⟨f, h0, hf⟩ := h
  set W := ⨆ f : {f : τ.V →ₗ[ℂ] π.V // ∀ g v, f (τ.ρ g v) = π.finPart g (f v)}, LinearMap.range f.1 with hW
  have hs : ∀ o, W ≤ W.comap (π.op o) := fun o => iSup_le fun f => by
    rintro _ ⟨v, rfl⟩
    by_cases ho : ∀ k', o ≠ .fin k'
    · exact Submodule.mem_iSup_of_mem ⟨π.op o ∘ₗ f.1, fun g v => by
        rw [LinearMap.comp_apply, f.2]
        exact Subtype.ext (LinearMap.congr_fun (act_fin_comm g o ho) (f.1 v).1)⟩ ⟨v, rfl⟩
    · push Not at ho
      obtain ⟨k, rfl⟩ := ho
      exact Submodule.mem_iSup_of_mem f ⟨τ.ρ k v, f.2 k v⟩
  rcases π.irred (W.map π.V.subtype) (Submodule.map_subtype_le _ _) (by
    rintro o _ ⟨x, hx, rfl⟩
    exact ⟨_, hs o hx, rfl⟩) with e | e
  · refine (h0 (LinearMap.range_eq_bot.1 (le_bot_iff.1 ?_))).elim
    rw [← Submodule.map_bot π.V.subtype] at e
    rw [← Submodule.map_injective_of_injective π.V.subtype_injective e]
    exact le_iSup (fun f : {f : τ.V →ₗ[ℂ] π.V // ∀ g v, f (τ.ρ g v) = π.finPart g (f v)} => LinearMap.range f.1) ⟨f, hf⟩
  · exact Submodule.map_injective_of_injective π.V.subtype_injective (e.trans (Submodule.map_subtype_top _).symm)
end IsFinComp
end UpperTheory.V.Af
