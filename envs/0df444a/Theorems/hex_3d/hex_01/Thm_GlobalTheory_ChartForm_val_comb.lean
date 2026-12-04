-- Prove2me | Theorems.hex_3d.hex_01.Thm_GlobalTheory_ChartForm_val_comb
-- name    : GlobalTheory.ChartForm.val_comb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:17.425424+00:00
-- url     : https://prove2.me/theorems/3d018378-944c-50b9-bb54-af00cffff5ba
-- title:
--   Chart Form: val comb
-- statement:
--   The Chart Form construction uses the val comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdDivGroupChartFormsBasisAndDifferential.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdDivGroupChartFormsBasisAndDifferential.lean#L127-L130

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdDivGroupChartFormsBasisAndDifferential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartForm
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {d : ℕ} (c : QLog.Chart G d)

theorem GlobalTheory.ChartForm.val_comb (a : Fin d → O) (n : ℕ) :
    (Fintype.linearCombination O c.form a).1 n = lvl c n a := by sorry
