-- Prove2me | solution 1 for GlobalTheory.SchurNear.conj_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:49:59.434489+00:00
-- url     : https://prove2.me/submissions/40233daa-f68b-4814-9ec8-82f968b71377

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_0f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall
import Theorems.hex_06.hex_e1.Thm_GlobalTheory_SchurNear_conj_one
import Theorems.hex_28.hex_8e.Thm_GlobalTheory_SchurNear_lowUni_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
theorem _root_.solution (p : R →+* T) (Y : Matrix (Fin (r + 1)) (Fin (m + 1)) R)
    (k : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) (hk : k.map p = 1) :
    (conjLowUni Y k).map p = 1 := by
  rw [← conj_one (Y.map p), conjLowUni, conjLowUni, Matrix.map_mul, Matrix.map_mul, lowUni_map, lowUni_map, hk,
    Matrix.map_neg _ (map_neg p)]
end GlobalTheory.SchurNear
