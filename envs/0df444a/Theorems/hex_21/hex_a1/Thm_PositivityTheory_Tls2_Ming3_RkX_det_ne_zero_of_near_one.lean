-- Prove2me | Theorems.hex_21.hex_a1.Thm_PositivityTheory_Tls2_Ming3_RkX_det_ne_zero_of_near_one
-- name    : PositivityTheory.Tls2.Ming3.RkX.det_ne_zero_of_near_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:01:42.421796+00:00
-- url     : https://prove2.me/theorems/21a16951-574e-5344-9109-a9d0c73ccc89
-- title:
--   Rk X: det ne zero of near one
-- statement:
--   The Rk X construction uses the det ne zero of near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/DetNeZeroOfNearOne.lean#L8-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/DetNeZeroOfNearOne.lean#L8-L50

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_7e.hex_f1.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_DetNeZeroOfNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Ming3 PositivityTheory.Tls2.Ming3.RkX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Tls2.Ming3.RkX.det_ne_zero_of_near_one {j : ℕ} (A : Matrix (Fin j) (Fin j) k)
    (hA : ∀ i l, valuation k (A i l - (1 : Matrix (Fin j) (Fin j) k) i l) < 1) : A.det ≠ 0 := by sorry
