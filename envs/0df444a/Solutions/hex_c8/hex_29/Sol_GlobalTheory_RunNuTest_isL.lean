-- Prove2me | solution 1 for GlobalTheory.RunNuTest.isL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:14.841376+00:00
-- url     : https://prove2.me/submissions/90bb1059-2ae1-4973-9100-0656fe1104e2

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_68.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_WindowsAllowOffCentre
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Theorems.hex_c4.hex_b6.Thm_GlobalTheory_RunNuTest_gap_nonneg
import Theorems.hex_93.hex_aa.Thm_GlobalTheory_RunNuTest_fdiv_toNat
import Theorems.hex_9b.hex_ab.Thm_Formalism_MainNotions_DIV_Cons_gapZ_ofGaps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunNuTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons NumberField IsDedekindDomain
variable {D : D7} {j : ℕ}
namespace GlobalTheory.RunNuTest
theorem _root_.solution (ka : WeightFamilies.Wt D j) (T nW : ℕ) (hW : Even nW)
    (h : ∀ τ (i : Fin (D.R.sigW j).1), ¬ i.1 + 1 < (D.R.sigW j).1 → (WeightFamilies.dimY D j + 2) * nW + 2 * D.R.r ≤ ka.aP τ i) :
    WeightAlgebra.IsL D ka (lWt D ka T nW hW) T nW := by
  refine ⟨rfl, fun τ i => ?_, fun τ i => ?_⟩
  · show WeightAlgebra.gapZ (ofGaps _) i = _
    rw [gapZ_ofGaps]; unfold lGapP
    split_ifs with hi
    · exact fdiv_toNat _ _ (by have := gap_nonneg (ka.aPlus_antitone τ) i; omega)
    · refine fdiv_toNat _ _ ?_
      have := h τ i hi
      zify at this
      linarith
  · show WeightAlgebra.gapZ (ofGaps _) i = _
    rw [gapZ_ofGaps]; unfold lGapM
    split_ifs with hi
    · exact fdiv_toNat _ _ (by have := gap_nonneg (ka.aM_anti τ) i; omega)
    · exact fdiv_toNat _ _ (by positivity)
end GlobalTheory.RunNuTest
