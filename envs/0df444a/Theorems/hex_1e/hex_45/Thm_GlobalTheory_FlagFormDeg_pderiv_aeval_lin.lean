-- Prove2me | Theorems.hex_1e.hex_45.Thm_GlobalTheory_FlagFormDeg_pderiv_aeval_lin
-- name    : GlobalTheory.FlagFormDeg.pderiv_aeval_lin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:26.784919+00:00
-- url     : https://prove2.me/theorems/1e45a63d-e50d-590e-86b8-d7983c5114a0
-- title:
--   Flag Form Deg: pderiv aeval lin
-- statement:
--   The Flag Form Deg construction uses the pderiv aeval lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L76-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L76-L92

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
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
omit [Fintype E]

theorem GlobalTheory.FlagFormDeg.pderiv_aeval_lin (r : V → MvPolynomial E ℝ) (e : E) (c : V → ℝ) (h : ∀ x, pderiv e (r x) = C (c x))
    (P : MvPolynomial V ℝ) :
    pderiv e (aeval r P) = aeval r (∑ x, C (c x) * pderiv x P) := by sorry
