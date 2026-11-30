-- Prove2me | Theorems.hex_37.hex_36.Thm_GlobalTheory_FlagPoly_FunctionalForm_ev_invForm
-- name    : GlobalTheory.FlagPoly.FunctionalForm.ev_invForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:54:02.990103+00:00
-- url     : https://prove2.me/theorems/3736c07f-0169-4205-9862-ab0500964458
-- title:
--   Functional Form: ev inv Form
-- statement:
--   The Functional Form construction uses the ev inv Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorFunctionalCoefficientBounded.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorFunctionalCoefficientBounded.lean#L38-L45

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_59.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPowerStatement
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorFunctionalCoefficientBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.FunctionalForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]

theorem GlobalTheory.FlagPoly.FunctionalForm.ev_invForm (j : ℕ) (al be : ι → ℝ) (lam : ι → Fin N → ℝ) :
    ev lam (invForm j al be) = ∑ τ, ((al τ - be τ) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), lam τ i + be τ * ∑ i, lam τ i) := by sorry
