-- Prove2me | Theorems.hex_2f.hex_77.Thm_GlobalTheory_T_flag_degree_pos_regular_dominant
-- name    : GlobalTheory.T.flag_degree_pos_regular_dominant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:22:26.709312+00:00
-- url     : https://prove2.me/theorems/2f77980b-d4b9-413c-b948-d5785fc04f29
-- title:
--   T: flag degree pos regular dominant
-- statement:
--   The T construction uses the flag degree pos regular dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreePosRegularDominantStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreePosRegularDominantStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominant
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_9a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_degree_pos_regular_dominant : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (lam : ι → Fin N → ℝ), (RegDom lam → 0 < flagDeg ι N lam) ∧ (Dom lam → 0 ≤ flagDeg ι N lam) := by sorry
