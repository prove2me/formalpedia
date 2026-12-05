-- Prove2me | Theorems.hex_04.hex_c9.Thm_GlobalTheory_FlagAnti_formDeg_eq_zero
-- name    : GlobalTheory.FlagAnti.formDeg_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:56:27.026561+00:00
-- url     : https://prove2.me/theorems/04c93c09-8558-58f0-9c9c-d8c177275668
-- title:
--   Flag Anti: form Deg eq zero
-- statement:
--   The Flag Anti construction uses the form Deg eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L169-L173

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

theorem GlobalTheory.FlagAnti.formDeg_eq_zero {ω : FormPol ι N} {k : ℕ} (hω : ω.IsHomogeneous k) (hk : k ≠ dimFl ι N) :
    formDeg ω = 0 := by sorry
