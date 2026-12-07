-- Prove2me | solution 2 for GlobalTheory.SatakeInv.tinv_tinv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:40:14.721559+00:00
-- url     : https://prove2.me/submissions/81be760d-38e2-44ac-a6ae-766b38666567

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open Matrix
variable {K : Type} [Field K] {r : ℕ}
theorem solution (g : GL (Fin r) K) : tinv (tinv g) = g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
