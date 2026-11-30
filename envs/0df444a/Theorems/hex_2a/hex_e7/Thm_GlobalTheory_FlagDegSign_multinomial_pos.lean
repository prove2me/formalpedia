-- Prove2me | Theorems.hex_2a.hex_e7.Thm_GlobalTheory_FlagDegSign_multinomial_pos
-- name    : GlobalTheory.FlagDegSign.multinomial_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:34:02.385531+00:00
-- url     : https://prove2.me/theorems/2ae73e0f-91e1-4bdd-b4a4-230c46339b65
-- title:
--   Flag Deg Sign: multinomial pos
-- statement:
--   The Flag Deg Sign construction uses the multinomial pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreePosRegularDominant.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreePosRegularDominant.lean#L69-L72

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagDegSign
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]

theorem GlobalTheory.FlagDegSign.multinomial_pos :
    (0 : ℝ) < ((permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))).multinomial : ℝ) := by sorry
