-- Prove2me | Theorems.hex_1d.hex_48.Thm_GlobalTheory_T_scalarPoincareDetRatioPower_rmul_borel
-- name    : GlobalTheory.T.scalarPoincareDetRatioPower_rmul_borel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:35:39.240746+00:00
-- url     : https://prove2.me/theorems/1d482485-f5d8-5f6e-8489-cb497c9c81ce
-- title:
--   T: scalar Poincare Det Ratio Power rmul borel
-- statement:
--   The T construction uses the scalar Poincare Det Ratio Power rmul borel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarPoincareDetRatioPowerRmulBorelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarPoincareDetRatioPowerRmulBorelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ed.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerRmulBorel
import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_71.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerRmulBorelStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.scalarPoincareDetRatioPower_rmul_borel : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r) (k : ℕ) (x b : Frame X.Ψ r), b ∈ Bor X.Ψ r → qS X x0 k (rmul x b) = bchar (laS X k) b * qS X x0 k x := by sorry
