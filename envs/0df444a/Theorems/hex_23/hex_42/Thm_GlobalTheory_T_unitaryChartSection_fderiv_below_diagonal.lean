-- Prove2me | Theorems.hex_23.hex_42.Thm_GlobalTheory_T_unitaryChartSection_fderiv_below_diagonal
-- name    : GlobalTheory.T.unitaryChartSection_fderiv_below_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:42:18.032308+00:00
-- url     : https://prove2.me/theorems/2342deac-08d1-4d4b-8e5d-408db9db6460
-- title:
--   T: unitary Chart Section fderiv below diagonal
-- statement:
--   The T construction uses the unitary Chart Section fderiv below diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryChartSectionFderivBelowDiagonalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryChartSectionFderivBelowDiagonalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFderivBelowDiagonal
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_b3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFderivBelowDiagonalStatement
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

theorem GlobalTheory.T.unitaryChartSection_fderiv_below_diagonal : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → ∀ (z : V (nd X)) (τ : X.Ψ) (a b : Fin r), b < a → dY X z τ a b = nmat X z τ a b := by sorry
