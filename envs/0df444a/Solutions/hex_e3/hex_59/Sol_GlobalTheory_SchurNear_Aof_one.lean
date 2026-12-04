-- Prove2me | solution 1 for GlobalTheory.SchurNear.Aof_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:27:07.837518+00:00
-- url     : https://prove2.me/submissions/9cbbc629-ec18-4ca1-b713-1f9090d7d05c

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_0f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_SchurNear_blk_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt Filter
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SchurNear
variable {E : Type} [Field E] [NumberField E] {α : Type}
variable {R T : Type} [CommRing R] [CommRing T] {m r : ℕ}
namespace GlobalTheory.SchurNear
theorem _root_.solution : Aof (1 : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) = 1 := by
  rw [Aof, blk_one, Matrix.toBlocks_fromBlocks₁₁]
end GlobalTheory.SchurNear
