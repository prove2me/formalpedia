-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.serMap_homS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:30.946823+00:00
-- url     : https://prove2.me/submissions/55a3bfbc-397b-4928-9a71-cb22635f8e3c

import Mathlib
import Definitions.hex_c4.hex_1b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProjA
import Definitions.hex_65.hex_03.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProj
import Theorems.hex_7a.hex_75.Thm_ReciprocityTheory_ChartRestriction_L1_serMap_sum
import Theorems.hex_ff.hex_af.Thm_ReciprocityTheory_ChartRestriction_L1_coeff_polMap
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_L1_coeff_mem_mul
import Theorems.hex_cf.hex_74.Thm_ReciprocityTheory_ChartRestriction_L1_coeff_mem_pow
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_L1_coeff_mem_X
import Theorems.hex_07.hex_93.Thm_ReciprocityTheory_ChartRestriction_L1_serMap_mul
import Theorems.hex_29.hex_68.Thm_ReciprocityTheory_ChartRestriction_L1_serMap_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
variable {E : Type} [Field E]
variable (k : Subfield E)
variable {k}
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (ψ : E →+ E) (hψ : ∀ c ∈ k, ∀ x, ψ (c * x) = c * ψ x) {U : PowerSeries E}
    (hU : ∀ n, PowerSeries.coeff n U ∈ k) (m : ℕ) (Q : E[X]) :
    serMap ψ (homS U m Q) = homS U m (polMap ψ m Q) := by
  unfold homS
  rw [serMap_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hW : ∀ n, PowerSeries.coeff n (U ^ i * PowerSeries.X ^ (2 * (m - i))) ∈ k :=
    coeff_mem_mul k (coeff_mem_pow k hU i) (coeff_mem_pow k (coeff_mem_X k) _)
  rw [coeff_polMap, if_pos hi', mul_assoc, mul_assoc, mul_comm (PowerSeries.C (Q.coeff i)),
    serMap_mul ψ hψ hW, serMap_C, mul_comm]
end ReciprocityTheory.ChartRestriction.L1
