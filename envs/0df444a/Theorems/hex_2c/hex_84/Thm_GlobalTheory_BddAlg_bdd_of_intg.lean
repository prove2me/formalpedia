-- Prove2me | Theorems.hex_2c.hex_84.Thm_GlobalTheory_BddAlg_bdd_of_intg
-- name    : GlobalTheory.BddAlg.bdd_of_intg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:47.807808+00:00
-- url     : https://prove2.me/theorems/2c847f93-5028-5178-8fb4-b22408d59f4d
-- title:
--   Bdd Alg: bdd of intg
-- statement:
--   The Bdd Alg construction uses the bdd of intg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L87-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L87-L87

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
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
omit [IsUltrametricDist K]

theorem GlobalTheory.BddAlg.bdd_of_intg {S : MvPowerSeries σ K} (h : Intg S) : Bdd S := by sorry
