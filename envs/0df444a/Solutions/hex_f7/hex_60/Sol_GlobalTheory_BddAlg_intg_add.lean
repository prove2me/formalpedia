-- Prove2me | solution 1 for GlobalTheory.BddAlg.intg_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:52:16.840808+00:00
-- url     : https://prove2.me/submissions/0a4a93c7-6ca2-40c5-acf5-ab26fb382f27

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
import Theorems.hex_25.hex_a5.Thm_GlobalTheory_BddAlg_Le_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
namespace GlobalTheory.BddAlg
theorem _root_.solution {S T : MvPowerSeries σ K} (h : Intg S) (h' : Intg T) : Intg (S + T) := by
  have := Le.add (c := 1) (d := 1) h h'
  rwa [max_self] at this
end GlobalTheory.BddAlg
