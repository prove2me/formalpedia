-- Prove2me | solution 1 for LateralTheory.DivDb.GenSpecProof.ypow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:53:22.58745+00:00
-- url     : https://prove2.me/submissions/51fcc993-846a-4cb2-b5df-6536dd564d83

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof
import Theorems.hex_a7.hex_f2.Thm_LateralTheory_DivDb_GenSpecProof_tp
import Theorems.hex_e4.hex_2f.Thm_LateralTheory_DivDb_GenSpecProof_xpow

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
theorem _root_.solution {p : Fin n → Mat C N} {x : Mat C N} {π : Equiv.Perm (Fin n)} (hp : Sys p)
    (hx : ∀ j, x * p j = p (π j) * x) (τ : Fin n → C) (m : ℕ) (k : Fin n) :
    (x * ∑ j, τ j • p j) ^ m * p k = (∏ s ∈ range m, τ ((π^[s]) k)) • (x ^ m * p k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, xpow hx, prod_range_succ,
      ← smul_smul, pow_succ', mul_assoc x (x ^ m), xpow hx]
    congr 1
    rw [← mul_assoc, mul_assoc x, tp hp, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc]
end LateralTheory.DivDb.GenSpecProof
