-- Prove2me | solution 1 for GlobalTheory.FockAlg.HarmStable.degZero_omAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:34:37.943621+00:00
-- url     : https://prove2.me/submissions/34b86d36-6591-4307-b72e-c9edada0e56c

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Theorems.hex_cf.hex_78.Thm_GlobalTheory_FockAlg_HarmStable_degZero_omE
import Theorems.hex_11.hex_d6.Thm_Formalism_BasicNotions_TH_omAct_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmStable
variable {p q r s : ℕ}
namespace GlobalTheory.FockAlg.HarmStable
theorem _root_.solution {M : Matrix (Ln p q r s) (Ln p q r s) ℂ}
    (h : ∀ l l', linePos l ≠ linePos l' → M l l' = 0) : DegZero (omAct p q r s M) := by
  intro d P hP
  rw [omAct_apply, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun l' _ => ?_
  by_cases hl : linePos l = linePos l'
  · exact Submodule.smul_mem _ _ (degZero_omE hl d P hP)
  · rw [h l l' hl, zero_smul]; exact Submodule.zero_mem _
end GlobalTheory.FockAlg.HarmStable
