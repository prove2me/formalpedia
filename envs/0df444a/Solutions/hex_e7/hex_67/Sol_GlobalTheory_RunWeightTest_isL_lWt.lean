-- Prove2me | solution 1 for GlobalTheory.RunWeightTest.isL_lWt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:50:20.327277+00:00
-- url     : https://prove2.me/submissions/2409640d-476a-4a5d-82bd-a672e8ea3492

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ThetaMemLattice
import Definitions.hex_93.hex_06.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EntriesOfGaps
import Theorems.hex_ad.hex_83.Thm_GlobalTheory_RunWeightTest_gapZ_nonneg
import Theorems.hex_9b.hex_ab.Thm_Formalism_MainNotions_DIV_Cons_gapZ_ofGaps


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
open GlobalTheory GlobalTheory.RunWeightTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons
variable {D : D7} {j : ℕ}
namespace GlobalTheory.RunWeightTest
theorem _root_.solution (ka : WeightFamilies.Wt D j) (T nW : ℕ) (hW : Even nW)
    (h : ∀ τ (i : Fin (D.R.sigW j).1), i.1 + 1 = (D.R.sigW j).1 →
      ((WeightFamilies.dimY D j : ℤ) + 2) * nW + 2 * D.R.r ≤ ka.aP τ i) :
    WeightAlgebra.IsL D ka (lWt D ka T nW hW) T nW := by
  have hp : (0 : ℤ) ≤ (WeightAlgebra.Tp D j T : ℕ) := by positivity
  refine ⟨rfl, fun τ i => ?_, fun τ i => ?_⟩
  · show WeightAlgebra.gapZ (ofGaps (lGapP D ka T nW τ)) i = _
    rw [gapZ_ofGaps]; unfold lGapP
    split_ifs with hi
    · exact Int.toNat_of_nonneg (Int.fdiv_nonneg (by have := gapZ_nonneg (ka.aPlus_antitone τ) i; omega) hp)
    · exact Int.toNat_of_nonneg (Int.fdiv_nonneg (by have := h τ i (by have := i.2; omega); omega) hp)
  · show WeightAlgebra.gapZ (ofGaps (lGapM D ka T τ)) i = _
    rw [gapZ_ofGaps]; unfold lGapM
    split_ifs with hi
    · exact Int.toNat_of_nonneg (Int.fdiv_nonneg (by have := gapZ_nonneg (ka.aM_anti τ) i; omega) hp)
    · exact Int.toNat_of_nonneg (Int.fdiv_nonneg (by positivity) hp)
end GlobalTheory.RunWeightTest
