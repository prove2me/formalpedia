-- Prove2me | solution 1 for LateralTheory.E.LZIdemPowProof.mul_right_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:41.662424+00:00
-- url     : https://prove2.me/submissions/4c2dfc1c-729e-49df-908d-a33453d13476

import Definitions.hex_e5.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_NoetherianLocalChartOverlapFiniteComplement
import Definitions.hex_0c.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_MulRightMem
import Theorems.hex_8e.hex_80.Thm_LateralTheory_E_LZIdemPowProof_mul_left_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemPowProof
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
namespace LateralTheory.E.LZIdemPowProof
theorem _root_.solution (S : Subalgebra A K) (I : Ideal A) {s y : K} (hs : s ∈ S)
    (hy : y ∈ I • Subalgebra.toSubmodule S) : y * s ∈ I • Subalgebra.toSubmodule S := by
  rw [mul_comm]; exact mul_left_mem S I hs hy
end LateralTheory.E.LZIdemPowProof
