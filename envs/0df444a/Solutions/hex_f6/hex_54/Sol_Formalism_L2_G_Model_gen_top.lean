-- Prove2me | solution 1 for Formalism.L2.G.Model.gen_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:32:44.259727+00:00
-- url     : https://prove2.me/submissions/7d88599d-1f5d-4cc0-9c29-9fe3428cc837

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Theorems.hex_33.hex_8f.Thm_Formalism_L2_G_Model_rel_divPow
import Theorems.hex_7b.hex_df.Thm_Formalism_L2_G_Model_rel_binom
import Theorems.hex_fb.hex_66.Thm_Formalism_L2_G_Model_span_top_of
import Theorems.hex_a3.hex_92.Thm_Formalism_L2_G_Model_stab_list
import Theorems.hex_10.hex_d9.Thm_Formalism_L2_G_Model_sw_weyl_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
variable {K k ν}
variable (K k ν)
variable {K k ν}
namespace Formalism.L2.G.Model
theorem _root_.solution [CharZero K] (hν : Antitone ν) :
    Submodule.span K {x | ∃ u ∈ Umon (EV K k ν), x = u (hwV K k ν hν)} = ⊤ := by
  set T := Submodule.span K {x | ∃ u ∈ Umon (EV K k ν), x = u (hwV K k ν hν)} with hT
  have hE : ∀ a b, ∀ x ∈ T, EV K k ν a b x ∈ T := by
    intro a b
    have h1 : T ≤ T.comap (EV K k ν a b) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      exact Submodule.subset_span ⟨EV K k ν a b * u,
        Submonoid.mul_mem _ (Submonoid.subset_closure ⟨(a, b), rfl⟩) hu, rfl⟩
    exact fun x hx => h1 hx
  have hdiv : ∀ a b j, ∀ x ∈ T, divPowE (EV K k ν) a b j x ∈ T := by
    intro a b j x hx
    unfold divPowE
    rw [LinearMap.smul_apply, ← List.prod_replicate]
    exact Submodule.smul_mem _ _ (stab_list T _ (fun g hg => by
      rw [List.eq_of_mem_replicate hg]; exact hE a b) x hx)
  have hbin : ∀ a j, ∀ x ∈ T, binomE (EV K k ν) a j x ∈ T := by
    intro a j x hx
    unfold binomE
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ (stab_list T _ (fun g hg => ?_) x hx)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    intro y hy
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact Submodule.sub_mem _ (hE a a y hy) (Submodule.smul_mem _ _ hy)
  have hw : ∀ w, ∃ y ∈ T, (y : PK K k) = applyWord K w (hw K le_rfl ν) := by
    intro w
    induction w with
    | nil => exact ⟨hwV K k ν hν, Submodule.subset_span ⟨1, Submonoid.one_mem _, rfl⟩, rfl⟩
    | cons c w ih =>
      obtain ⟨a, b, j⟩ := c
      obtain ⟨y, hy, hyw⟩ := ih
      by_cases hab : a = b
      · subst hab
        refine ⟨binomE (EV K k ν) a j y, hbin a j y hy, ?_⟩
        rw [rel_binom a j y, hyw]
        rfl
      · refine ⟨divPowE (EV K k ν) a b j y, hdiv a b j y hy, ?_⟩
        rw [rel_divPow a b hab j y, hyw]
        rfl
  choose f hfT hf using hw
  have h2 : Submodule.span K (Set.range fun w => (f w : PK K k)) = dualWeyl K k k ν := by
    refine Eq.trans ?_ (sw_weyl_eq K k k le_rfl ν hν)
    unfold weyl
    congr 2
    funext w
    exact hf w
  rw [eq_top_iff, ← span_top_of f h2, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact hfT w
end Formalism.L2.G.Model
