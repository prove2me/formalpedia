-- Prove2me | solution 1 for GlobalTheory.Published.LanglandsSumTests.linked_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:18:40.983525+00:00
-- url     : https://prove2.me/submissions/894de7a0-a42d-4b0f-a897-3b021d1a2248

import Mathlib
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
import Definitions.hex_cb.hex_40.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NonemptyEquivParIndZero_c8508f005ecf5534
import Theorems.hex_8f.hex_bb.Thm_GlobalTheory_Published_LanglandsSumTests_jhMult_parInd
import Theorems.hex_63.hex_96.Thm_GlobalTheory_Published_LanglandsSumTests_nonempty_equiv_prod
import Theorems.hex_ba.hex_a8.Thm_GlobalTheory_Published_LanglandsSumTests_isL_char
import Theorems.hex_e0.hex_cf.Thm_GlobalTheory_Published_LanglandsSumTests_equiv_of_isL
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_8f.hex_05.Thm_GlobalTheory_LocGL_IrrGL_tw_ofChar
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_55.hex_2e.Thm_GlobalTheory_LocGL_isL_detRep_two
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_SmGL_jhMult_congr_left
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine Matrix
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LanglandsSumTests
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {χ : kˣ →* ℂˣ}
namespace GlobalTheory.Published.LanglandsSumTests
theorem _root_.solution (hχ : IsSmoothChar χ) :
    ∃ (𝔪 𝔫 : Multiset (Segment k)) (π₁ π₂ : IrrRep (GL (Fin 1) k)),
      IsL 𝔪 π₁.ρ ∧ IsL 𝔫 π₂.ρ ∧ ¬ (prod₂ π₁.ρ π₂.ρ).IsIrreducible ∧
      (∃ π : IrrRep (GL (Fin (1 + 1)) k), IsL (𝔪 + 𝔫) π.ρ) ∧
        ∀ π : IrrRep (GL (Fin (1 + 1)) k), IsL (𝔪 + 𝔫) π.ρ → jhMult π.ρ (prod₂ π₁.ρ π₂.ρ) = 1 := by
  have hη := hχ.mul (isSmoothChar_absPow (k := k) (1 / 2))
  obtain ⟨φ⟩ := nonempty_equiv_prod hχ
  refine ⟨_, _, IrrRep.det (Fin 1) χ hχ, IrrRep.det (Fin 1) _ (hχ.mul (isSmoothChar_absPow 1)),
    isL_char (IrrGL.isCusp_ofChar χ hχ) hχ rfl,
    isL_char ((IrrGL.isCusp_ofChar χ hχ).nu 1) _ (IrrGL.tw_ofChar _ _ hχ (isSmoothChar_absPow _)),
    fun H => (jhMult_parInd hη).2 (GlobalTheory.Parabolic.isIrreducible_of_equiv φ.symm H),
    ⟨IrrRep.det (Fin 2) _ hη, isL_detRep_two hχ⟩, fun π h => ?_⟩
  obtain ⟨e⟩ := equiv_of_isL hχ h
  have h1 := jhMult_congr_right (detRep (Fin 2) (χ * absPow k (1 / 2))) φ
  rw [(jhMult_parInd hη).1] at h1
  have h2 := jhMult_congr_left e (prod₂ (detRep (Fin 1) χ) (detRep (Fin 1) (χ * absPow k 1)))
  exact h2.trans h1.symm
end GlobalTheory.Published.LanglandsSumTests
