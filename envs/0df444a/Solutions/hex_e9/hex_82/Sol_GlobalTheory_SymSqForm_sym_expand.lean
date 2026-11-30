-- Prove2me | solution 1 for GlobalTheory.SymSqForm.sym_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:39.133872+00:00
-- url     : https://prove2.me/submissions/20b7a029-5d7b-4683-8804-7ceebfdf774a

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}
namespace GlobalTheory.SymSqForm
theorem _root_.solution (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z.IsSymm) :
    Z = ∑ i, ∑ j, (Z i j / 2) • Q (e i) (e j) := by
  ext a b
  have hs : Z b a = Z a b := by simpa using congrFun (congrFun hZ a) b
  simp [Matrix.sum_apply, Q, vecMulVec_apply, e, Pi.single_apply, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, hs]
end GlobalTheory.SymSqForm
