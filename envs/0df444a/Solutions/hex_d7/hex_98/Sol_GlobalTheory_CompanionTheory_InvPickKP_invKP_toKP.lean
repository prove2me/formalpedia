-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InvPickKP.invKP_toKP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:19:12.909533+00:00
-- url     : https://prove2.me/submissions/6637b924-49c7-44ab-a70b-48d5255ba7d5

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEvaluationOfMemAdjoin
import Definitions.hex_5f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPickReal
import Theorems.hex_62.hex_24.Thm_GlobalTheory_CompanionTheory_InvPickKP_evalCartan_toCartan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvPickKP
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.RealMult (Pair2 Inv2 ev2)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.InvPickKP
theorem _root_.solution {a : FreeAlgebra ℂ (Bool × Fin n × Fin n)} (h : Inv2 a) : InvKP n (toKP a) := by
  intro V _ _ E1 E2 hE c d
  rw [evalCartan_toCartan]
  exact h V E1 E2 ⟨hE.1, hE.2.1, hE.2.2⟩ c d
end GlobalTheory.CompanionTheory.InvPickKP
