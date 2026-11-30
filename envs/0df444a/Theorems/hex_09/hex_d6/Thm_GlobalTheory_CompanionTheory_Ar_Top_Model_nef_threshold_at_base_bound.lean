-- Prove2me | Theorems.hex_09.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_nef_threshold_at_base_bound
-- name    : GlobalTheory.CompanionTheory.Ar.Top.Model.nef_threshold_at_base_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:51:48.028646+00:00
-- url     : https://prove2.me/theorems/09d67c38-8505-4451-a5da-822e4b72bb73
-- title:
--   Model: nef threshold at base bound
-- statement:
--   The Model construction uses the nef threshold at base bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/DegreeTautologicalLineProjectiveLine.lean#L84-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/DegreeTautologicalLineProjectiveLine.lean#L84-L106

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Model
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.Model.nef_threshold_at_base_bound [Nonempty Ψ] {j : ℕ} (hN : 1 ≤ N) {u : Wt Ψ N} {g : ℝ} (h : WeightHyp j u g) :
    NefThreshold j (bigB0 u g) u := by sorry
