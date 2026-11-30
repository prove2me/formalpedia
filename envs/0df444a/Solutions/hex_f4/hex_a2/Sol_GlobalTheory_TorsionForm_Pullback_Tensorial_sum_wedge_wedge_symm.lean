-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.Tensorial.sum_wedge_wedge_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:03:46.091476+00:00
-- url     : https://prove2.me/submissions/19e17755-8f8d-4ca6-ad32-20597233cbe1

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_wedge_anticomm
import Theorems.hex_50.hex_b9.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_wedge_sum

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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial
namespace GlobalTheory.TorsionForm.Pullback.Tensorial
theorem _root_.solution {m n : ℕ} (e : Fin n → Fin m) (F : Fin n → Fin n → Ext m)
    (hF : ∀ i k, F i k = F k i) :
    ∑ k, wedge (e k) (∑ i, wedge (e i) (F i k)) = 0 := by
  simp only [wedge_sum]
  set S := ∑ k, ∑ i, wedge (e k) (wedge (e i) (F i k)) with hS
  have h2 : S = -S := by
    conv_lhs => rw [hS, Finset.sum_comm]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wedge_anticomm, hF]
  funext x
  have := congrFun h2 x
  simp only [Pi.neg_apply] at this
  show S x = 0
  linear_combination (1 / 2 : ℂ) * this
end GlobalTheory.TorsionForm.Pullback.Tensorial
