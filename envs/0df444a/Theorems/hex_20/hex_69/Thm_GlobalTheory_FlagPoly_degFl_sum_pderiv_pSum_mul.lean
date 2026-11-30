-- Prove2me | Theorems.hex_20.hex_69.Thm_GlobalTheory_FlagPoly_degFl_sum_pderiv_pSum_mul
-- name    : GlobalTheory.FlagPoly.degFl_sum_pderiv_pSum_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:40.626004+00:00
-- url     : https://prove2.me/theorems/2069fdd9-1f3f-41fa-aaa4-ed801715b22e
-- title:
--   Flag Poly: deg Fl sum pderiv p Sum mul
-- statement:
--   The Flag Poly construction uses the deg Fl sum pderiv p Sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalPowerSum.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalPowerSum.lean#L31-L49

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSum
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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.degFl_sum_pderiv_pSum_mul (s : Finset (Fin N)) (k : ℕ) (Q : Pol ι N) (τ σ : ι)
    (hk : 1 ≤ k) :
    degFl ι N (∑ i ∈ s, pderiv (τ, i) (pSum σ k * Q)) =
      if τ = σ then (k : ℝ) * degFl ι N ((∑ i ∈ s, X (τ, i) ^ (k - 1)) * Q) else 0 := by sorry
