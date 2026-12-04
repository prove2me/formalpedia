-- Prove2me | solution 1 for UpperTheory.V.Lit.Bor.span_le_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:16:10.321226+00:00
-- url     : https://prove2.me/submissions/d9ae662f-f654-4061-87c4-a1155f203932

import Mathlib
import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Theorems.hex_be.hex_9f.Thm_UpperTheory_V_Lit_Bor_mem_tens
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct ComplexOrder
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Bor
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace UpperTheory.V.Lit.Bor
theorem _root_.solution {d : ℕ} {P : W → Prop} {N : Submodule ℂ W} (h : ∀ φ, P φ → φ ∈ N) :
    Submodule.span ℂ {x : W ⊗[ℂ] (Fin d → ℂ) | ∃ φ v, P φ ∧ x = φ ⊗ₜ[ℂ] v} ≤ tens d N := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨φ, v, hφ, rfl⟩
  exact mem_tens.2 fun i => by rw [cmp_tmul]; exact N.smul_mem _ (h φ hφ)
end UpperTheory.V.Lit.Bor
