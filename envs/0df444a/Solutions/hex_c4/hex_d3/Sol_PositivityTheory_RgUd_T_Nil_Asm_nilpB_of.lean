-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Asm.nilpB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:51:34.914173+00:00
-- url     : https://prove2.me/submissions/761f561c-5255-4cee-bf2d-c72ff36b7242

import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
import Definitions.hex_72.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_Assembly
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a9.hex_25.Thm_PositivityTheory_RgUd_T_Nil_Asm_bez
import Theorems.hex_aa.hex_54.Thm_PositivityTheory_RgUd_T_Nil_Asm_four_prod
import Theorems.hex_b1.hex_b1.Thm_PositivityTheory_RgUd_T_Nil_Asm_free_etale_sheaf_zmod_exists_hom_sending_generator
import Theorems.hex_3b.hex_e4.Thm_PositivityTheory_RgUd_T_Nil_Asm_prod_supp
import Theorems.hex_b8.hex_56.Thm_PositivityTheory_RgUd_T_Nil_Asm_pull_inv
import Theorems.hex_b4.hex_12.Thm_PositivityTheory_RgUd_T_Nil_Asm_pull_kills


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
namespace PositivityTheory.RgUd.T.Nil.Asm
theorem _root_.solution (fourP : FourP (k := k)) (orbP : OrbP (k := k)) (locQ : LocQ (k := k)) (baseP : BaseP (k := k)) :
    NilpB (k := k) := by
  unfold NilpB
  intro n Z hCR hH
  by_cases hd : dB0 Z = 0
  · exact baseP n Z hCR hd
  refine locQ n Z hCR fun y ξ hξ hinv => ?_
  have hmono : ∀ η : (Sp k n → ℂ) →ₗ[ℂ] ℂ, Supp η (Fib Z y) → Supp η (Bz Z ×ˢ Set.univ) := by
    intro η hη f hf hvan
    refine hη f hf fun p hp => hvan p ?_
    have hp' : p ∈ (Bz Z ∩ qZ Z ⁻¹' {y}) ×ˢ (Set.univ : Set (Fin n → k)) := hp
    exact ⟨hp'.1.1, hp'.2⟩
  obtain ⟨t, ht0, ht1⟩ := free_etale_sheaf_zmod_exists_hom_sending_generator k
  obtain ⟨𝓕, hF1, hF2, hF3, hF4, hF5, hF6⟩ := fourP n Z hCR
  obtain ⟨a, ha, hP⟩ := orbP n Z hCR (Nat.pos_of_ne_zero hd) t ht1 y
  have hξB := hmono ξ hξ
  have hFξ := hP (𝓕 ξ) (hF2 ξ y hξ) (hF3 ξ hξB hinv) (hH (𝓕 ξ) (hF1 ξ hξB) (hF3 ξ hξB hinv))
  have hξK := hP ξ hξ hinv (hH ξ hξB hinv)
  have hc : 1 < (nabs k t)⁻¹ := one_lt_inv_iff₀.2 ⟨ht0, ht1⟩
  have key : ξ ∈ (supportedIn (UU : Set (Sp k n))).dualAnnihilator := by
    refine bez _ (pull Z t) (pull Z t⁻¹) (pull_inv Z hCR t).1 (pull_inv Z hCR t).2 ?_
      ((nabs k t)⁻¹) hc (dB0 Z) a ha ξ ?_ ?_
    · intro m hm
      rw [Submodule.mem_dualAnnihilator] at hm ⊢
      exact pull_kills Z hCR t m hm
    · rw [Submodule.mem_dualAnnihilator]
      exact hξK
    · rw [Submodule.mem_dualAnnihilator]
      refine (hF4 _ (prod_supp Z hCR t _ a ξ hξB)).2 ?_
      intro f hf
      have hfu : f ∈ supportedIn (Set.univ : Set (Sp k n)) :=
        (show f ∈ supportedIn (Set.univ : Set (Sp k n)) ↔
            (IsLocallyConstant f ∧ HasCompactSupport f) ∧ Function.support f ⊆ Set.univ from Iff.rfl).2
          ⟨((show f ∈ supportedIn (UU : Set (Sp k n)) ↔
            (IsLocallyConstant f ∧ HasCompactSupport f) ∧ Function.support f ⊆ UU from Iff.rfl).1 hf).1,
            Set.subset_univ _⟩
      rw [four_prod Z hCR 𝓕 hF1 hF5 hF6 t a ξ hξB f hfu]
      exact hFξ f hf
  exact (Submodule.mem_dualAnnihilator ξ).1 key
end PositivityTheory.RgUd.T.Nil.Asm
