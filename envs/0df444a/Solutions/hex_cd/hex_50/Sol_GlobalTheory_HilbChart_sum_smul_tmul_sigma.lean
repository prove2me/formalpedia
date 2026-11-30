-- Prove2me | solution 1 for GlobalTheory.HilbChart.sum_smul_tmul_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:23:55.367618+00:00
-- url     : https://prove2.me/submissions/852b46f5-3f83-4935-bef7-b9616212f727

import Mathlib
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfQuotient
import Theorems.hex_b2.hex_cc.Thm_GlobalTheory_HilbChart_coord_one_tmul_basis
import Theorems.hex_8d.hex_06.Thm_GlobalTheory_HilbChart_sum_smul_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbChart
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {N r : ℕ}
  (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) {S : Type} [CommRing S] [Algebra A S]
namespace GlobalTheory.HilbChart
theorem _root_.solution (c : Fin N → Fin r → S) (v : Fin r → S) (hc : ∀ k, c (σ k) = Pi.single k 1) :
    coord e c (∑ k, v k • ((1:S) ⊗ₜ[A] e (σ k))) = v := by
  simp only [map_sum, map_smul, coord_one_tmul_basis, hc, sum_smul_single]
end GlobalTheory.HilbChart
