-- Prove2me | solution 1 for GlobalTheory.FockAlg.MinFirst.hw_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:05:31.133248+00:00
-- url     : https://prove2.me/submissions/775dfea3-717b-4fe8-b61e-eb8ff4a8972f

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
import Theorems.hex_52.hex_42.Thm_GlobalTheory_FockAlg_MinFirst_mem_hwSub
import Theorems.hex_31.hex_45.Thm_GlobalTheory_FockAlg_MinFirst_isKC_diag
import Theorems.hex_e9.hex_0f.Thm_GlobalTheory_FockAlg_MinFirst_isKC_pos
import Theorems.hex_f4.hex_5f.Thm_GlobalTheory_JointHarm_IsSide_mem_hwSub
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_TensorHW_isKC_diag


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
variable {p q : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.FockAlg.MinFirst
theorem _root_.solution {a : Mat p q →ₗ[ℂ] Module.End ℂ V} {b : Mat p q →ₗ[ℂ] Module.End ℂ V'}
    (g : V →ₗ[ℂ] V') (hg : ∀ Z, IsKC Z → ∀ v, g (a Z v) = b Z (g v)) {μ : Ix p q → ℚ}
    {U : Submodule ℂ V} (hU : KStable a U) (hinj : ∀ u ∈ U, g u = 0 → u = 0) {u : V} (hu : u ∈ U)
    (hv : g u ∈ hwSub b μ) : u ∈ hwSub a μ := by
  rw [mem_hwSub] at hv ⊢
  refine ⟨fun i => hinj _ (U.sub_mem (hU _ (isKC_diag i) _ hu) (U.smul_mem _ hu)) ?_,
    fun i j hij => hinj _ (hU _ (isKC_pos hij) _ hu) ?_⟩
  · rw [map_sub, map_smul, hg _ (isKC_diag i), hv.1 i]
  · rw [hg _ (isKC_pos hij), hv.2 i j hij]
end GlobalTheory.FockAlg.MinFirst
