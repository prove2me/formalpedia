-- Prove2me | Theorems.hex_14.hex_ea.Thm_GlobalTheory_Mean4_NearWall_offWall_gap
-- name    : GlobalTheory.Mean4.NearWall.offWall_gap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:37.442368+00:00
-- url     : https://prove2.me/theorems/14ea738b-f4e2-5135-a32d-d0a2b909898c
-- title:
--   Near Wall: off Wall gap
-- statement:
--   The Near Wall construction uses the off Wall gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L60-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L60-L83

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_3b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.NearWall
variable {D : D7} (Y : ShimX D.what₂.Tau)

theorem GlobalTheory.Mean4.NearWall.offWall_gap (τ₀ : D.what₂.Tau) (t c₀ : ℝ) (u : Wt Y) (hu : u ∈ wallSet (N := Y.N) Y.j τ₀ c₀)
    (τ : D.what₂.Tau) (a b : Fin Y.N) (hab : (b : ℕ) = a + 1) :
    ((τ = τ₀ ∧ (b : ℕ) = Y.j) → offWall Y τ₀ t u τ a - offWall Y τ₀ t u τ b = 2 * t) ∧
    (¬ (τ = τ₀ ∧ (b : ℕ) = Y.j) → c₀ ≤ offWall Y τ₀ t u τ a - offWall Y τ₀ t u τ b) := by sorry
