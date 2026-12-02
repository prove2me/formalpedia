-- Prove2me | Theorems.hex_40.hex_ee.Thm_GlobalTheory_T_unitaryChartSectionFrameEntriesFDeriv_skew
-- name    : GlobalTheory.T.unitaryChartSectionFrameEntriesFDeriv_skew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:42:08.281562+00:00
-- url     : https://prove2.me/theorems/40ee101f-4034-4245-9c41-b2e41dc5fe9b
-- title:
--   T: unitary Chart Section Frame Entries FDeriv skew
-- statement:
--   The T construction uses the unitary Chart Section Frame Entries FDeriv skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryChartSectionFrameEntriesFDerivSkewStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryChartSectionFrameEntriesFDerivSkewStatement.lean#L8-L9

import Mathlib
import Definitions.hex_37.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFrameEntriesFDerivSkew
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_7c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFrameEntriesFDerivSkewStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryChartSectionFrameEntriesFDeriv_skew : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → ∀ (z : V (nd X)) (τ : X.Ψ) (a b : Fin r), dY X z τ b a * ((sgn X.p0 (b : ℕ) : ℝ) : ℂ) + ((sgn X.p0 (a : ℕ) : ℝ) : ℂ) * conj (dY X z τ a b) = 0 := by sorry
