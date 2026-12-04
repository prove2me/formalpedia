-- Prove2me | solution 1 for GlobalTheory.SchurExt.AdBridge.det_conjLowUni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:23.297771+00:00
-- url     : https://prove2.me/submissions/3a114aa0-9505-4daa-9f9f-ca25106634a8

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowerUnipotentConjBlockFormulas
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogIdealSupportFinite
import Theorems.hex_c7.hex_bc.Thm_GlobalTheory_SchurExt_AdBridge_det_lowUni

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.AdBridge
variable {R : Type} [CommRing R] {m r : ℕ}
namespace GlobalTheory.SchurExt.AdBridge
theorem _root_.solution (Y : Matrix (Fin (r + 1)) (Fin (m + 1)) R) (k : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) :
    (conjLowUni Y k).det = k.det := by
  rw [conjLowUni, Matrix.det_mul, Matrix.det_mul, det_lowUni, det_lowUni]; ring
end GlobalTheory.SchurExt.AdBridge
