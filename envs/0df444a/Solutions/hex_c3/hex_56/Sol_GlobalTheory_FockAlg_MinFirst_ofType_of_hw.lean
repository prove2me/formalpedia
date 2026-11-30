-- Prove2me | solution 1 for GlobalTheory.FockAlg.MinFirst.ofType_of_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:05:15.183147+00:00
-- url     : https://prove2.me/submissions/4055ad6d-7924-4c7d-8070-247edeb79eb8

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_4a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDegreeLeOfHomogeneousFockWeightVector
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_43.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmEFormAndDegree
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Theorems.hex_9d.hex_80.Thm_GlobalTheory_FockAlg_MinFirst_kLie1
import Theorems.hex_c9.hex_9a.Thm_GlobalTheory_FockAlg_MinFirst_wts1
import Theorems.hex_9b.hex_68.Thm_GlobalTheory_FockPolGK_pol_locFin_weights
import Theorems.hex_45.hex_06.Thm_GlobalTheory_T_glBlock_finiteDim_module_structure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.MinFirst
variable {p q r s : ℕ} {M1 : GKMod p q} {M2 : GKMod r s}
  {f : Pol p q r s →ₗ[ℂ] TensorProduct ℂ M1.V M2.V}
namespace GlobalTheory.FockAlg.MinFirst
theorem _root_.solution {μ : Ix p q → ℚ} {P : Pol p q r s} (h : P ∈ hwSub (fockAct1 p q r s) μ) :
    OfType (fockAct1 p q r s) μ P := by
  by_cases h0 : P = 0
  · subst h0
    refine ⟨⊥, inferInstance, Submodule.zero_mem _, fun X _ w hw => ?_,
      fun ν w hw h => absurd ((Submodule.mem_bot ℂ).1 hw) h.1⟩
    rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]
  · obtain ⟨W, fW, hP, sW⟩ := ((GlobalTheory.FockPolGK.pol_locFin_weights p q r s).1 P).1
    exact ((GlobalTheory.T.glBlock_finiteDim_module_structure p q _ _ kLie1 W fW sW fun v _ => wts1 v).2.2.2 μ P hP ⟨h0, h⟩).2.1
end GlobalTheory.FockAlg.MinFirst
