-- Prove2me | Theorems.hex_10.hex_47.Thm_GlobalTheory_HodgeDegPos_facM_pos
-- name    : GlobalTheory.HodgeDegPos.facM_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:35.966183+00:00
-- url     : https://prove2.me/theorems/104711c8-f157-41aa-9033-6f83e28abbf2
-- title:
--   Hodge Deg Pos: fac M pos
-- statement:
--   The Hodge Deg Pos construction uses the fac M pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L18-L19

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

theorem GlobalTheory.HodgeDegPos.facM_pos (m : S →₀ ℕ) : 0 < facM m := by sorry
