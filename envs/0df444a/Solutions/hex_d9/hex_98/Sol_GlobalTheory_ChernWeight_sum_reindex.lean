-- Prove2me | solution 1 for GlobalTheory.ChernWeight.sum_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:04:01.692958+00:00
-- url     : https://prove2.me/submissions/f8a7fa3a-4efc-42e3-8d90-0081026a61a6

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open Filter Topology
open GlobalTheory GlobalTheory.ChernWeight
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.ChernWeight
theorem _root_.solution (kap : ℂ) (lam : Fin n → ℝ) (c : Fin n → ℂ) (θ : Fin n → Fin n → ℂ) :
    -(kap * ∑ i, ((-lam i : ℝ) : ℂ) *
        -(c i - ∑ l ∈ Finset.Ioi i, θ l i + ∑ l ∈ Finset.Iio i, θ i l)) =
      kap * ∑ i, ∑ l ∈ Finset.Ioi i, ((lam i - lam l : ℝ) : ℂ) * θ l i +
        -(kap * ∑ i, (lam i : ℂ) * c i) := by
  have hre : ∑ i, (lam i : ℂ) * ∑ l ∈ Finset.Iio i, θ i l =
      ∑ i, ∑ l ∈ Finset.Ioi i, (lam l : ℂ) * θ l i := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm' fun i l => by simp [Finset.mem_Iio, Finset.mem_Ioi]
  have h1 : ∑ i, ((-lam i : ℝ) : ℂ) *
        -(c i - ∑ l ∈ Finset.Ioi i, θ l i + ∑ l ∈ Finset.Iio i, θ i l) =
      ∑ i, (lam i : ℂ) * c i - ∑ i, ∑ l ∈ Finset.Ioi i, (lam i : ℂ) * θ l i +
        ∑ i, (lam i : ℂ) * ∑ l ∈ Finset.Iio i, θ i l := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; push_cast; ring
  have h2 : ∑ i, ∑ l ∈ Finset.Ioi i, ((lam i - lam l : ℝ) : ℂ) * θ l i =
      ∑ i, ∑ l ∈ Finset.Ioi i, (lam i : ℂ) * θ l i -
        ∑ i, ∑ l ∈ Finset.Ioi i, (lam l : ℂ) * θ l i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  rw [h1, h2, hre]; ring
end GlobalTheory.ChernWeight
