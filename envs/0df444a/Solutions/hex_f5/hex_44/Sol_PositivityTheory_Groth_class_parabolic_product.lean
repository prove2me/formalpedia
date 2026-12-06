-- Prove2me | solution 1 for PositivityTheory.Groth.class_parabolic_product
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:09:34.800061+00:00
-- url     : https://prove2.me/submissions/6115c6d2-6eba-4d8c-abca-8678dba0d65e

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_d7.hex_65.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_of_surjective
import Theorems.hex_20.hex_87.Thm_GlobalTheory_ProdLength_hasFiniteLength_of_injective
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_ef.hex_8b.Thm_P2M_GlobalTheory_ProdLength_prod__hasFiniteLength_8e022a2cd153
import Theorems.hex_95.hex_de.Thm_P2M_PositivityTheory_Groth_prod__ses_left_44626557d3ce
import Theorems.hex_40.hex_e1.Thm_PositivityTheory_Groth_class_additive_exact
import Theorems.hex_46.hex_a0.Thm_PositivityTheory_Groth_class_product_irreducible_left
import Theorems.hex_00.hex_4e.Thm_PositivityTheory_Groth_class_product_zero_left
import Theorems.hex_16.hex_37.Thm_PositivityTheory_Groth_class_subsingleton
import Theorems.hex_4c.hex_8f.Thm_PositivityTheory_Groth_induction_length
import Theorems.hex_57.hex_16.Thm_PositivityTheory_Groth_mulR_add_left
import Theorems.hex_b7.hex_29.Thm_PositivityTheory_Groth_mulR_zero_left
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
theorem solution {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GL (Fin r) k) V) (π₂ : Representation ℂ (GL (Fin t) k) W)
    (h₁ : HasFiniteLength π₁) (h₂ : HasFiniteLength π₂) (s₁ : IsSmooth π₁) (s₂ : IsSmooth π₂) :
    cl0 (prod₂ π₁ π₂) = mulR (cl0 π₁) (cl0 π₂) := by
  have hBZ := GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness
  refine induction_length (fun Y _ _ ρ => IsSmooth ρ → HasFiniteLength ρ →
      cl0 (prod₂ ρ π₂) = mulR (cl0 ρ) (cl0 π₂)) ?_ ?_ ?_ π₁ s₁ h₁ s₁ h₁
  · intro Y _ _ _ ρ _ _
    rw [class_product_zero_left, class_subsingleton ρ, mulR_zero_left]
  · intro Y _ _ ρ hs hi _ _
    exact class_product_irreducible_left ρ hs hi π₂ s₂ h₂
  · intro A B C _ _ _ _ _ _ α β γ i q hi hq he hsβ hfβ hα hγ _ _
    have hsα : IsSmooth α := (IsSubquotient.of_injective i hi).isSmooth hsβ
    have hsγ : IsSmooth γ := (IsSubquotient.of_surjective q hq).isSmooth hsβ
    have hfα : HasFiniteLength α := GlobalTheory.ProdLength.hasFiniteLength_of_injective i hi hfβ
    have hfγ : HasFiniteLength γ := GlobalTheory.JacquetBlocks.hasFiniteLength_of_surjective q hq hfβ
    obtain ⟨I, Q, hI, hQ, hE⟩ := prod₂_ses_left π₂ i q hi hq he hsβ s₂
    rw [class_additive_exact I Q hI hQ hE (GlobalTheory.ProdLength.prod₂_hasFiniteLength hBZ k r t B W β π₂ hfβ h₂ hsβ s₂),
      hα hsα hfα, hγ hsγ hfγ, ← mulR_add_left, ← class_additive_exact i q hi hq he hfβ]
