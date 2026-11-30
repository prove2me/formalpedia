-- Prove2me | Theorems.hex_48.hex_a5.Thm_GlobalTheory_FlagPoly_dom_of_mem_wallSet
-- name    : GlobalTheory.FlagPoly.dom_of_mem_wallSet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:55.74739+00:00
-- url     : https://prove2.me/theorems/48a5df16-0899-474c-89c4-7c655e1b1b83
-- title:
--   Flag Poly: dom of mem wall Set
-- statement:
--   The Flag Poly construction uses the dom of mem wall Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSetCompactDominant.lean#L30-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSetCompactDominant.lean#L30-L52

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_48.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominant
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
variable {ι : Type} {N : ℕ}

theorem GlobalTheory.FlagPoly.dom_of_mem_wallSet (j : ℕ) (τ₀ : ι) {c : ℝ} (hc : 0 ≤ c) {lam : ι → Fin N → ℝ}
    (h : lam ∈ wallSet (N := N) j τ₀ c) : Dom lam := by sorry
