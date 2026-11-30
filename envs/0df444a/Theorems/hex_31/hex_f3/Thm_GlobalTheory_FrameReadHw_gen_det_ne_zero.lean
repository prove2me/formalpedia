-- Prove2me | Theorems.hex_31.hex_f3.Thm_GlobalTheory_FrameReadHw_gen_det_ne_zero
-- name    : GlobalTheory.FrameReadHw.gen_det_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:40:04.24223+00:00
-- url     : https://prove2.me/theorems/31f343dc-49fe-57c1-b84f-7b61ff8bb588
-- title:
--   Frame Read Hw: gen det ne zero
-- statement:
--   The Frame Read Hw construction uses the gen det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameReadingLeadingMinorProductExtremal.lean#L190-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameReadingLeadingMinorProductExtremal.lean#L190-L199

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameReadingLeadingMinorProductExtremal
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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
open GlobalTheory GlobalTheory.FrameReadHw
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical

theorem GlobalTheory.FrameReadHw.gen_det_ne_zero {Ix : Type} (K : Type) [Field K] (n : ℕ) (t : Ix) : (gen K n t).det ≠ 0 := by sorry
