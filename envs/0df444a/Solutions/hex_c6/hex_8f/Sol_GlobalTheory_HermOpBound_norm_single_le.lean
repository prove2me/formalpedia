-- Prove2me | solution 1 for GlobalTheory.HermOpBound.norm_single_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:04:15.910127+00:00
-- url     : https://prove2.me/submissions/42f198f7-eda6-4b6b-a267-209c37a1a440

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound
namespace GlobalTheory.HermOpBound
theorem _root_.solution {n : ℕ} (a : Fin n) : ‖(Pi.single a (1:ℂ) : Fin n → ℂ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by
    by_cases h : i = a <;> simp [Pi.single_apply, h])
end GlobalTheory.HermOpBound
