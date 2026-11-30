-- Prove2me | Theorems.hex_34.hex_35.Thm_GlobalTheory_FlagPoly_degFl_monomial_eq_zero_of_repeat
-- name    : GlobalTheory.FlagPoly.degFl_monomial_eq_zero_of_repeat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:19.033798+00:00
-- url     : https://prove2.me/theorems/34357164-af27-5d68-b8a3-20314a1a7644
-- title:
--   Flag Poly: deg Fl monomial eq zero of repeat
-- statement:
--   The Flag Poly construction uses the deg Fl monomial eq zero of repeat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClassDegreeOne.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClassDegreeOne.lean#L22-L37

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_11.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly

theorem GlobalTheory.FlagPoly.degFl_monomial_eq_zero_of_repeat {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (m : (ι × Fin N) →₀ ℕ) (τ : ι) (a b : Fin N) (hab : a ≠ b) (h : m (τ, a) = m (τ, b)) :
    degFl ι N (monomial m (1 : ℝ)) = 0 := by sorry
