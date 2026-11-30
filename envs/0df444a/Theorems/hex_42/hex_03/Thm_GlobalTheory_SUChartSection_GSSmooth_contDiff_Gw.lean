-- Prove2me | Theorems.hex_42.hex_03.Thm_GlobalTheory_SUChartSection_GSSmooth_contDiff_Gw
-- name    : GlobalTheory.SUChartSection.GSSmooth.contDiff_Gw
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:06:52.876803+00:00
-- url     : https://prove2.me/theorems/42033e1d-2f52-4b9b-927c-4375f962ef52
-- title:
--   GSSmooth: cont Diff Gw
-- statement:
--   The GSSmooth construction uses the cont Diff Gw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnGramSchmidtUpperTriangularFactor.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnGramSchmidtUpperTriangularFactor.lean#L48-L53

import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_23.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnGramSchmidtUpperTriangularFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SUChartSection GlobalTheory.SUChartSection.GSSmooth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SUChartSection.GSSmooth.contDiff_Gw (X : Data E r) (τ : X.Ψ) (a b : Fin r) :
    ContDiff ℝ ∞ fun w : V (nd X) => PoinPf.Gw X w τ a b := by sorry
