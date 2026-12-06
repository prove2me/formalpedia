-- Prove2me | solution 1 for GlobalTheory.T.action_unipotent_radical_real
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:34:33.863025+00:00
-- url     : https://prove2.me/submissions/add9cf4b-a9fd-4bd7-89ce-c60dc3bfc5ca

import Mathlib
import Definitions.hex_a9.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionUnipotentRadicalReal
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_4e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionUnipotentRadicalRealStatement
import Theorems.hex_68.hex_66.Thm_GlobalTheory_CompanionTheory_PairBridge_actUU_of
import Theorems.hex_69.hex_9a.Thm_GlobalTheory_T_pair_multiplicity_generic_unitary
import Theorems.hex_79.hex_83.Thm_GlobalTheory_T_pair_multiplicity_top_cycle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.PairBridge
open CompanionTheory.D.LK (Pos key)
open PositivityTheory.RgBcC.RealD (annL creL liftL xL bdL adLL adCL evLc evLv evKP kA pA inUU omU SuppL DegL IsPairA)
open GlobalTheory.CompanionTheory.PairMult (annq creq liftq Tl Ts bdq adLq lFq c1 c2 ev2 evB SuppQ DegQ inUL inKU omQ topq PairRel IsSubL)
variable {n : ℕ}
theorem actUU : PositivityTheory.RgBcC.RealD.ActUU := actUU_of GlobalTheory.T.pair_multiplicity_generic_unitary GlobalTheory.T.pair_multiplicity_top_cycle
end GlobalTheory.CompanionTheory.PairBridge
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
set_option maxHeartbeats 1000000
theorem solution : PositivityTheory.RgBcC.RealD.ActUU := by
  first | exact @GlobalTheory.CompanionTheory.PairBridge.actUU | exact GlobalTheory.CompanionTheory.PairBridge.actUU | (intros; apply GlobalTheory.CompanionTheory.PairBridge.actUU <;> assumption)
