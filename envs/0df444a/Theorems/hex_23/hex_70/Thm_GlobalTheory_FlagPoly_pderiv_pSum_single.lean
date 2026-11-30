-- Prove2me | Theorems.hex_23.hex_70.Thm_GlobalTheory_FlagPoly_pderiv_pSum_single
-- name    : GlobalTheory.FlagPoly.pderiv_pSum_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:35:31.739726+00:00
-- url     : https://prove2.me/theorems/23705259-f7fc-431e-993a-3a285d6c5b6a
-- title:
--   Flag Poly: pderiv p Sum single
-- statement:
--   The Flag Poly construction uses the pderiv p Sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalPowerSum.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalPowerSum.lean#L12-L29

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

theorem GlobalTheory.FlagPoly.pderiv_pSum_single (τ σ : ι) (i : Fin N) (k : ℕ) :
    pderiv (τ, i) (pSum σ k : Pol ι N) =
      if τ = σ then C (k : ℝ) * X (τ, i) ^ (k - 1) else 0 := by sorry
