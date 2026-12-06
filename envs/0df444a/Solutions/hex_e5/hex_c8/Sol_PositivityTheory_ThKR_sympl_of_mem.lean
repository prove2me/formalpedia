-- Prove2me | solution 1 for PositivityTheory.ThKR.sympl_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:19.832174+00:00
-- url     : https://prove2.me/submissions/903698e2-f533-4eb7-9e10-7ea2154e90d4

import Mathlib
import Definitions.hex_51.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieG
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Definitions.hex_d6.hex_00.Def_Development_WeilBound_ThetaLifts_Reductions_SymplOfMem
import Theorems.hex_50.hex_64.Thm_PositivityTheory_RL_Up_sympl_eq
import Theorems.hex_34.hex_42.Thm_PositivityTheory_ThKF_E_sympl_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKR
open Complex Matrix Filter Topology GlobalTheory.RealWeil PositivityTheory.RL PositivityTheory.RL.Up
variable {l : Type} [Fintype l] [DecidableEq l]
namespace PositivityTheory.ThKR
theorem _root_.solution {A : Matrix (l ⊕ l) (l ⊕ l) ℝ} (h : A ∈ Matrix.symplecticGroup l ℝ) (w w' : l ⊕ l → ℝ) :
    sympl (A *ᵥ w) (A *ᵥ w') = sympl w w' := by
  rw [sympl_eq, sympl_eq, neg_inj, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    ← Matrix.mul_assoc, SymplecticGroup.mem_iff'.1 h]
end PositivityTheory.ThKR
