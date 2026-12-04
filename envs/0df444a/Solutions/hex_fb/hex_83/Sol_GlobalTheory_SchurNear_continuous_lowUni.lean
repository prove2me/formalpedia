-- Prove2me | solution 1 for GlobalTheory.SchurNear.continuous_lowUni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:09.780486+00:00
-- url     : https://prove2.me/submissions/158c1e27-cea8-454c-8bd0-520a220e234e

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_0f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall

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
variable [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.SchurNear
theorem _root_.solution : Continuous (lowUni : Matrix (Fin (r + 1)) (Fin (m + 1)) R → _) :=
  (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_id continuous_const).matrix_submatrix _ _
end GlobalTheory.SchurNear
