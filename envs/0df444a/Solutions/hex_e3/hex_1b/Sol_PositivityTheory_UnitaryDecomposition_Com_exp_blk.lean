-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.exp_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:23.184673+00:00
-- url     : https://prove2.me/submissions/ae19170c-f485-4154-8fb1-ac64c97dc121

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
import Theorems.hex_b5.hex_58.Thm_PositivityTheory_UnitaryDecomposition_Com_blk_apply
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_88.hex_9f.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_exp_fromBlocks
import Theorems.hex_e2.hex_0f.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_exp_reindex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL PI.DSInfCharCap CompanionTheory.D.Upq.Sm
variable {n : ℕ} (e : Fin n ⊕ Unit ≃ Fin (n + 1))
variable {e} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool}
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) : NormedSpace.exp (blk e (X, 0)) = emb e (NormedSpace.exp X) := by
  rw [blk_apply, Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.exp_reindex, Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.exp_fromBlocks, zero_smul, NormedSpace.exp_zero]
  rfl
end PositivityTheory.UnitaryDecomposition.Com
