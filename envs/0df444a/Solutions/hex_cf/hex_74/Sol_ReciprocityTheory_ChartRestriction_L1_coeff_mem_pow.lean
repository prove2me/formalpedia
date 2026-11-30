-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.coeff_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:15:13.233292+00:00
-- url     : https://prove2.me/submissions/994a3bc8-a3d8-4db5-a2d2-8129ff078ca6

import Mathlib
import Definitions.hex_c4.hex_1b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProjA
import Definitions.hex_65.hex_03.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProj
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_L1_coeff_mem_mul
import Theorems.hex_a7.hex_68.Thm_ReciprocityTheory_ChartRestriction_L1_coeff_mem_one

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
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution {S : PowerSeries E} (hS : ∀ n, PowerSeries.coeff n S ∈ k) (i : ℕ) :
    ∀ n, PowerSeries.coeff n (S ^ i) ∈ k := by
  induction i with
  | zero => simpa using coeff_mem_one k
  | succ i ih => rw [pow_succ]; exact coeff_mem_mul k ih hS
end ReciprocityTheory.ChartRestriction.L1
