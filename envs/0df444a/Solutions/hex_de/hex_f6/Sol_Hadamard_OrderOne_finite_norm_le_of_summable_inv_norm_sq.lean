-- Prove2me | solution 1 for Hadamard.OrderOne.finite_norm_le_of_summable_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:07:04.563818+00:00
-- url     : https://prove2.me/submissions/0a8d4f62-fb22-4c4c-9939-9272f168442f

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl

set_option autoImplicit false
open Filter
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i => (1 : ℝ) / ‖z i‖ ^ 2))
    {R : ℝ} (hR : 0 < R) :
    ({i : ι | ‖z i‖ ≤ R} : Set ι).Finite := by
  have ht : Tendsto (fun i : ι => (1 : ℝ) / ‖z i‖ ^ 2) cofinite (nhds 0) :=
    h.tendsto_cofinite_zero
  have hpos : (0 : ℝ) < (1 / R ^ 2 : ℝ) := by positivity
  have hsmall : ∀ᶠ i in cofinite, (1 : ℝ) / ‖z i‖ ^ 2 < 1 / R ^ 2 :=
    ht.eventually (Iio_mem_nhds hpos)
  have hfinite_compl : ({i : ι | ¬((1 : ℝ) / ‖z i‖ ^ 2 < 1 / R ^ 2)} : Set ι).Finite := by
    have : ({i : ι | (1 : ℝ) / ‖z i‖ ^ 2 < 1 / R ^ 2} : Set ι) ∈ (cofinite : Filter ι) := hsmall
    have : ({i : ι | (1 : ℝ) / ‖z i‖ ^ 2 < 1 / R ^ 2} : Set ι)ᶜ.Finite :=
      (Filter.mem_cofinite.1 this)
    simpa [Set.compl_ofPred] using this
  refine hfinite_compl.subset ?_
  intro i hi
  have hzpos : 0 < (‖z i‖ : ℝ) := norm_pos_iff.2 (hz0 i)
  have hzpos_sq : 0 < (‖z i‖ : ℝ) ^ 2 := by positivity
  have hsq_le : (‖z i‖ : ℝ) ^ 2 ≤ R ^ 2 := by
    have : (‖z i‖ : ℝ) ≤ R := hi
    have habs : |(‖z i‖ : ℝ)| ≤ |R| := by
      simpa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR] using this
    simpa using (sq_le_sq.2 habs)
  have hcontra : (1 : ℝ) / R ^ 2 ≤ (1 : ℝ) / ‖z i‖ ^ 2 :=
    one_div_le_one_div_of_le hzpos_sq hsq_le
  intro hlt
  exact (lt_irrefl (1 / R ^ 2)) (lt_of_le_of_lt hcontra hlt)
end Hadamard.OrderOne
