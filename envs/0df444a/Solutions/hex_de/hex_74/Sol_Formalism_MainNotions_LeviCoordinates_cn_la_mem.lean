-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_la_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:10.886728+00:00
-- url     : https://prove2.me/submissions/fa00630a-5667-4582-ac9b-a03cc86a0725

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Finset
open scoped ENNReal
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {a : ℕ} {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) (r : cn_Root a) : 0 < cn_la t r ∧ cn_la t r < 1 := by
  obtain ⟨hm, hb⟩ := ht
  rcases r with (p | p) | (x | x)
  · have h1 := hb p.1.1
    have h2 := hb p.1.2
    exact ⟨div_pos h1.1 h2.1, (div_lt_one h2.1).2 (hm p.2)⟩
  · have h1 := hb p.1.1
    have h2 := hb p.1.2
    refine ⟨mul_pos h1.1 h2.1, ?_⟩
    show t p.1.1 * t p.1.2 < 1
    nlinarith
  · have h1 := hb x
    refine ⟨pow_pos h1.1 2, ?_⟩
    show t x ^ 2 < 1
    nlinarith
  · have h1 := hb x
    exact ⟨h1.1, by show t x < 1; linarith⟩
end Formalism.MainNotions.LeviCoordinates
