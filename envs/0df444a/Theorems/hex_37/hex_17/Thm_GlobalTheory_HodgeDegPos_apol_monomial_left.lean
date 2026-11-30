-- Prove2me | Theorems.hex_37.hex_17.Thm_GlobalTheory_HodgeDegPos_apol_monomial_left
-- name    : GlobalTheory.HodgeDegPos.apol_monomial_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:36:10.7962+00:00
-- url     : https://prove2.me/theorems/37177700-116c-416b-bc20-66cec487f238
-- title:
--   Hodge Deg Pos: apol monomial left
-- statement:
--   The Hodge Deg Pos construction uses the apol monomial left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L43-L51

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

theorem GlobalTheory.HodgeDegPos.apol_monomial_left (Q : MvPolynomial S ℝ) (m : S →₀ ℕ) (c : ℝ) :
    apol (monomial m c) Q = c * (facM m * Q.coeff m) := by sorry
