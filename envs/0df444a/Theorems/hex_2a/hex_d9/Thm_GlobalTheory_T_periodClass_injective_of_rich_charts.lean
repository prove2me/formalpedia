-- Prove2me | Theorems.hex_2a.hex_d9.Thm_GlobalTheory_T_periodClass_injective_of_rich_charts
-- name    : GlobalTheory.T.periodClass_injective_of_rich_charts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:05:28.49808+00:00
-- url     : https://prove2.me/theorems/2ad9a2d6-83ec-5de7-b2d5-1e504782edb8
-- title:
--   T: period Class injective of rich charts
-- statement:
--   The T construction uses the period Class injective of rich charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodClassInjectiveOfRichChartsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodClassInjectiveOfRichChartsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_88.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodClassInjectiveOfRichCharts
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodClassInjectiveOfRichChartsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.periodClass_injective_of_rich_charts : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F), K.Rich → ∀ per per' : Λ →+ Hol F.V, K.perCl per = K.perCl per' → per = per' := by sorry
