-- Prove2me | Theorems.hex_0f.hex_a5.Thm_GlobalTheory_FlagAnti_weight_volExp
-- name    : GlobalTheory.FlagAnti.weight_volExp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:57:01.877893+00:00
-- url     : https://prove2.me/theorems/0fa5006b-37fc-52ad-8b19-bd2f89e9306e
-- title:
--   Flag Anti: weight vol Exp
-- statement:
--   The Flag Anti construction uses the weight vol Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L161-L167

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagAnti.weight_volExp : Finsupp.weight 1 (volExp : (ι × Fin N × Fin N) →₀ ℕ) = dimFl ι N := by sorry
