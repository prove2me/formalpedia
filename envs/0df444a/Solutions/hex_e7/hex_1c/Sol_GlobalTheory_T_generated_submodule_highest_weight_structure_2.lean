-- Prove2me | solution 2 for GlobalTheory.T.generated_submodule_highest_weight_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:13.597419+00:00
-- url     : https://prove2.me/submissions/21551bce-5aab-42c2-b76f-3d619f1b1419

import Mathlib
import Definitions.hex_95.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSubmoduleHighestWeightStructure
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSubmoduleHighestWeightStructureStatement
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_BlockReps_mem_gen
import Theorems.hex_c0.hex_23.Thm_GlobalTheory_BlockReps_stable_gen
import Theorems.hex_0d.hex_73.Thm_GlobalTheory_GenHW_block_span_hw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S : ℕ) (M : GKMod R S) (Λ : Ix R S → ℚ) (v : M.V), IsHW M.act Λ v →
    FiniteDimensional ℂ (GlobalTheory.BlockReps.gen M.act v) ∧
    IsKLieAct (restrAct M.act _ (GlobalTheory.BlockReps.stable_gen (act := M.act) v)) ∧
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub (restrAct M.act _ (GlobalTheory.BlockReps.stable_gen (act := M.act) v)) μ) ∧
    IsHW (restrAct M.act _ (GlobalTheory.BlockReps.stable_gen (act := M.act) v)) Λ ⟨v, GlobalTheory.BlockReps.mem_gen v⟩ ∧
    GlobalTheory.BlockReps.gen (restrAct M.act _ (GlobalTheory.BlockReps.stable_gen (act := M.act) v)) ⟨v, GlobalTheory.BlockReps.mem_gen v⟩ = ⊤ := by
  first | exact @GlobalTheory.GenHW.block_span_hw | exact GlobalTheory.GenHW.block_span_hw | (intros; apply GlobalTheory.GenHW.block_span_hw <;> assumption)
end _root_.GlobalTheory.T
