-- Prove2me | solution 1 for GlobalTheory.T.eq_of_isQuotIntFJ_of_isQuotIntFJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:16.112771+00:00
-- url     : https://prove2.me/submissions/ec36d84c-7b88-46c1-8cbe-6f81b05656cc

import Mathlib
import Definitions.hex_2e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotIntFJUnique
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_79.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotIntFJUniqueStatement
import Theorems.hex_ee.hex_14.Thm_GlobalTheory_QuotIntFJ_quotIntFJ_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n : Type) [Fintype n] [DecidableEq n] (c ρ : ℕ) (_ : 1 ≤ ρ) (_ : ρ < c) (ν : Measure k) [ν.IsAddHaarMeasure] (μX : Measure (GL n k)) [μX.IsHaarMeasure] (μG : Measure (GL (n ⊕ Fin c) k)) [μG.IsHaarMeasure] (f : GL (n ⊕ Fin c) k → ℂ) (z z' : ℂ), IsQuotIntFJ ν μX μG ρ f z → IsQuotIntFJ ν μX μG ρ f z' → z = z' := by
  first | exact @GlobalTheory.QuotIntFJ.quotIntFJ_unique | exact GlobalTheory.QuotIntFJ.quotIntFJ_unique | (intros; apply GlobalTheory.QuotIntFJ.quotIntFJ_unique <;> assumption)
end _root_.GlobalTheory.T
