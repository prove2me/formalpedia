-- Prove2me | Theorems.hex_35.hex_95.Thm_GlobalTheory_FlagFormDeg_apolar_sum_left
-- name    : GlobalTheory.FlagFormDeg.apolar_sum_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:01:30.381942+00:00
-- url     : https://prove2.me/theorems/3595f215-cb8f-5bb0-868a-a819635fc40f
-- title:
--   Flag Form Deg: apolar sum left
-- statement:
--   The Flag Form Deg construction uses the apolar sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L66-L72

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
omit [DecidableEq V]

theorem GlobalTheory.FlagFormDeg.apolar_sum_left {α : Type} (s : Finset α) (c : α → ℝ) (F : α → MvPolynomial V ℝ) (Q : MvPolynomial V ℝ) :
    apolar (∑ a ∈ s, C (c a) * F a) Q = ∑ a ∈ s, c a * apolar (F a) Q := by sorry
