-- Prove2me | Theorems.hex_47.hex_a1.Thm_GlobalTheory_Survey_CoverPinCounterexample_covPin_smul
-- name    : GlobalTheory.Survey.CoverPinCounterexample.covPin_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:43.6323+00:00
-- url     : https://prove2.me/theorems/47a17ac9-30ec-5d67-a1b7-410c0568f5d6
-- title:
--   Cover Pin Counterexample: cov Pin smul
-- statement:
--   The Cover Pin Counterexample construction uses the cov Pin smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/ExistsCovPinIff.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/ExistsCovPinIff.lean#L44-L46

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FullIffBijective
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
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
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CoverPinCounterexample
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) {n : ℕ}
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.Survey.CoverPinCounterexample.covPin_smul {Tup : Type} (dδ : Tup → DeltaDat Xo c n) (h : CovPin Xo c dδ) (a : ∀ t, (dδ t).c₂.F)
    (ha : ∀ t, a t ≠ 0) : CovPin Xo c (fun t => { dδ t with cδ := a t • (dδ t).cδ }) := by sorry
