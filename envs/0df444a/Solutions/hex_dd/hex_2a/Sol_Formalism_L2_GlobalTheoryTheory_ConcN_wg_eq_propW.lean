-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.wg_eq_propW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:43:00.807631+00:00
-- url     : https://prove2.me/submissions/ae9d30c4-2142-4152-978d-a251367721c8

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution (f m N g q₁ d : ℕ) :
    Wg f m N g q₁ d = (f : ℝ) / (g : ℝ) + (2 * (f : ℝ) / (g : ℝ) +
      23 * (f : ℝ) * Real.log (g : ℝ) / Real.sqrt (g : ℝ) +
      2 * (f : ℝ) * (m : ℝ) * (1 / (4 * ((min q₁ d : ℕ) : ℝ)) + (1 + Real.log (N : ℝ)) / ((g : ℝ) - 1)) +
      (N : ℝ) / 2 * (7 / 8 : ℝ) ^ f +
      Real.exp (-(f : ℝ) / (5 * Real.log (N : ℝ)))) := by
  unfold Wg
  ring
end Formalism.L2.GlobalTheoryTheory.ConcN
