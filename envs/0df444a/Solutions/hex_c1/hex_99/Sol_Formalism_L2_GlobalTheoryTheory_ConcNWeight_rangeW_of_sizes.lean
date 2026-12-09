-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcNWeight.rangeW_of_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:49.485208+00:00
-- url     : https://prove2.me/submissions/da9289a9-d511-4bc0-a785-defbebe31654

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_4a.hex_0a.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropertyWOfEstimates
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcNWeight
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.factG
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.neZeroG
variable {D : D7}
namespace Formalism.L2.GlobalTheoryTheory.ConcNWeight
theorem _root_.solution {x ε Cs : ℝ} (h : SizesRec D x ε Cs) (hx : 3 / 2 ≤ x ^ ε) : RangeW D := by
  unfold Formalism.L2.GlobalTheoryTheory.ConcN.SizesRec Formalism.L2.GlobalTheoryTheory.ConcN.SizesAt at h
  unfold RangeW
  refine ⟨(h 0).2.2.2.2.1, fun k => ?_⟩
  have hg := (h k).1
  have h2 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ)
    linarith
  have h12 : Real.exp 1 ^ 12 ≤ Real.exp (8 * x ^ ε) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have h3 : (2:ℝ) ^ 12 ≤ Real.exp 1 ^ 12 := by gcongr
  have h4 : ((2 ^ 12 : ℕ) : ℝ) ≤ (D.host.g k : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h4
end Formalism.L2.GlobalTheoryTheory.ConcNWeight
