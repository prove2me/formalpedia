-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.letter_enum_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:45:54.045221+00:00
-- url     : https://prove2.me/submissions/d6be8c44-fcf3-4cb6-9ca8-c9bc21b50a1f

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_91.hex_a1.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_mem_letters
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (i : Fin (Mj F j)) : F.fr (j - 1) 0 ≤ eL F j i :=
  (Finset.mem_Icc.1 (Finset.mem_filter.1 (letter_enum_mem_letters F j i)).1).1
end Formalism.MainNotions.G.symbolGeneratorData
