-- Prove2me | Theorems.hex_37.hex_d2.Thm_GlobalTheory_FlagFormDeg_pderiv_rootForm
-- name    : GlobalTheory.FlagFormDeg.pderiv_rootForm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:26.161678+00:00
-- url     : https://prove2.me/theorems/37d29928-eb62-59b2-9ba9-58c3551b0b57
-- title:
--   Flag Form Deg: pderiv root Form
-- statement:
--   The Flag Form Deg construction uses the pderiv root Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L129-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L129-L158

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [Fintype ι]

theorem GlobalTheory.FlagFormDeg.pderiv_rootForm (e : ι × Fin N × Fin N) (x : ι × Fin N) : pderiv e (rootForm x) = C (inc e x) := by sorry
