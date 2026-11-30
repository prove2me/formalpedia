-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.symbol_weight_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:14:03.96214+00:00
-- url     : https://prove2.me/submissions/8bff5eae-7715-464b-8f24-1fbf1d94938c

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_a4.hex_c1.Thm_Formalism_MainNotions_G_symbolGeneratorData_normal_iff_letter_column

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) (p : ℕ)
variable (K : ℕ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hn : Even n') (v : Fin (Mj F j) × Fin (r + K)) :
    symWt (r := r) (K := K) (LLs F j).toLetters (omL F j p) v =
      omL F j p v.1 * normalVariableWeight n' (r + K) r (rho F j (r + K) v) := by
  unfold symWt normalVariableWeight
  by_cases hN : IsNormal r (rho F j (r + K) v)
  · rw [if_pos ((normal_iff_letter_column F j K hn v).2 hN), if_pos hN, mul_one]
  · rw [if_neg (fun h => hN ((normal_iff_letter_column F j K hn v).1 h)), if_neg hN, mul_zero]
end Formalism.MainNotions.G.symbolGeneratorData
