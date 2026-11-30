-- Prove2me | Theorems.hex_0f.hex_2c.Thm_GlobalTheory_HodgeDegPos_apol_monomial
-- name    : GlobalTheory.HodgeDegPos.apol_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:19:40.094243+00:00
-- url     : https://prove2.me/theorems/0f2c055e-ebab-44a3-a8fd-3f8a63283cb7
-- title:
--   Hodge Deg Pos: apol monomial
-- statement:
--   The Hodge Deg Pos construction uses the apol monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L37-L41

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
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
open GlobalTheory GlobalTheory.HodgeDegPos
variable {S : Type} [Fintype S] [DecidableEq S]
omit [DecidableEq S]

theorem GlobalTheory.HodgeDegPos.apol_monomial (P : MvPolynomial S ℝ) (m : S →₀ ℕ) (c : ℝ) :
    apol P (monomial m c) = c * (facM m * P.coeff m) := by sorry
