-- Prove2me | Theorems.hex_31.hex_e9.Thm_GlobalTheory_T_unitaryChartSectionFrameEntriesFDeriv_diag_im
-- name    : GlobalTheory.T.unitaryChartSectionFrameEntriesFDeriv_diag_im
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:33:01.00389+00:00
-- url     : https://prove2.me/theorems/31e92211-4337-5c0f-b165-01e2c0f16f6e
-- title:
--   T: unitary Chart Section Frame Entries FDeriv diag im
-- statement:
--   The T construction uses the unitary Chart Section Frame Entries FDeriv diag im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryChartSectionFrameEntriesFDerivDiagImStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryChartSectionFrameEntriesFDerivDiagImStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFrameEntriesFDerivDiagIm
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_cb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFrameEntriesFDerivDiagImStatement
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

theorem GlobalTheory.T.unitaryChartSectionFrameEntriesFDeriv_diag_im : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → ∀ (z : V (nd X)) (τ : X.Ψ) (a : Fin r), (dY X z τ a a).im = 0 := by sorry
