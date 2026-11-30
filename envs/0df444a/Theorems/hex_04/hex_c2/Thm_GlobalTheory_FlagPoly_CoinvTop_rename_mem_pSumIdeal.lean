-- Prove2me | Theorems.hex_04.hex_c2.Thm_GlobalTheory_FlagPoly_CoinvTop_rename_mem_pSumIdeal
-- name    : GlobalTheory.FlagPoly.CoinvTop.rename_mem_pSumIdeal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:23:28.387839+00:00
-- url     : https://prove2.me/theorems/04c2c6bd-fe69-4018-bf28-32ba825422e8
-- title:
--   Coinv Top: rename mem p Sum Ideal
-- statement:
--   The Coinv Top construction uses the rename mem p Sum Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSumDecompositionHomogeneous.lean#L54-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSumDecompositionHomogeneous.lean#L54-L66

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.CoinvTop
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.CoinvTop.rename_mem_pSumIdeal (τ : ι) {d : ℕ} {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous d)
    (hd : N * (N - 1) / 2 < d) : rename (fun i => (τ, i)) P ∈ pSumIdeal ι N := by sorry
