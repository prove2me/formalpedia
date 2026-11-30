-- Prove2me | solution 1 for LateralTheory.DivDb.GenSpecProof.xpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:51:01.397632+00:00
-- url     : https://prove2.me/submissions/cf9a9447-3719-44f4-9a63-f86fd7b586b1

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GenSpecProof
open LateralTheory.DivDb Finset
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.GenSpecProof
theorem _root_.solution {p : Fin n → Mat C N} {x : Mat C N} {π : Equiv.Perm (Fin n)}
    (hx : ∀ j, x * p j = p (π j) * x) (m : ℕ) (k : Fin n) :
    x ^ m * p k = p ((π^[m]) k) * x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, hx, mul_assoc, ← pow_succ',
      Function.iterate_succ_apply']
end LateralTheory.DivDb.GenSpecProof
