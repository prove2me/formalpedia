-- Prove2me | solution 1 for GlobalTheory.perfLevelOp_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T23:28:18.526092+00:00
-- url     : https://prove2.me/submissions/d563d23f-74ea-440b-bc48-5615fd448272

import Mathlib
import Definitions.hex_34.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectionExistsUniqueSubMatrixFrobeniusEq
import Theorems.hex_63.hex_2a.Thm_GlobalTheory_perfLevelOp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix
namespace GlobalTheory
theorem _root_.solution (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p]
    {ι : Type} [Fintype ι] (Q : Matrix ι ι (Perfection S p)) (n : ℕ) (w : ι → S) :
    (fun i => frobenius S p ((w - perfLevelOp p S Q (n + 1) w) i))
      = (fun i => frobenius S p (w i)) - perfLevelOp p S Q n (fun i => frobenius S p (w i)) := by
  ext i
  simp only [perfLevelOp_apply, Pi.sub_apply, map_sub]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  congr 1
  ext j
  congr 1
  rw [frobenius_def, Perfection.coeff_pow_p']
end GlobalTheory
