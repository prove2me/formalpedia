-- Prove2me | solution 1 for GlobalTheory.MomDual.hf_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:25.398162+00:00
-- url     : https://prove2.me/submissions/25b08c44-6fa8-46a6-94ca-b3982f8ad62b

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_41.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.MomDual
variable {g : ℕ}
namespace GlobalTheory.MomDual
theorem _root_.solution {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian) (z w : Fin g → ℂ) :
    hf Hm w z = conj (hf Hm z w) := by
  simp only [hf, map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : Hm j i = conj (Hm i j) := by
    have := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [h]; ring
end GlobalTheory.MomDual
