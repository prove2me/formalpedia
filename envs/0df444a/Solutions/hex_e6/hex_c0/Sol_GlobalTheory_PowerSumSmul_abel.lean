-- Prove2me | solution 1 for GlobalTheory.PowerSumSmul.abel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:40.516634+00:00
-- url     : https://prove2.me/submissions/f0382e76-679c-4c30-8c53-2dcba28a9785

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
import Theorems.hex_5a.hex_cf.Thm_GlobalTheory_PowerSumSmul_ext_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.PowerSumSmul
theorem _root_.solution (w r : Fin N → ℝ) (h0 : ∑ k ∈ range N, ext r k = 0) :
    ∑ i, -(w i) * r i =
      ∑ i ∈ range (N - 1), (ext w (i + 1) - ext w i) * ∑ k ∈ range (i + 1), ext r k := by
  have e1 : ∑ i, -(w i) * r i = ∑ i ∈ range N, ext w i • (fun k => -ext r k) i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ext w i • (fun k => -ext r k) i) N]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ext_fin, smul_eq_mul]
    ring
  rw [e1, Finset.sum_range_by_parts]
  simp only [Finset.sum_neg_distrib, h0, neg_zero, smul_zero, zero_sub, smul_eq_mul, mul_neg, ← sub_eq_add_neg]
  rw [← Finset.sum_neg_distrib]
  simp
end GlobalTheory.PowerSumSmul
