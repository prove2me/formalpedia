-- Prove2me | Theorems.hex_25.hex_98.Thm_GlobalTheory_Mean4_NearWall_abs_ev_delPol_le
-- name    : GlobalTheory.Mean4.NearWall.abs_ev_delPol_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:44:37.848307+00:00
-- url     : https://prove2.me/theorems/25980266-1444-5486-89c7-2c40b92618f2
-- title:
--   Near Wall: abs ev del Pol le
-- statement:
--   The Near Wall construction uses the abs ev del Pol le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L25-L40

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

theorem GlobalTheory.Mean4.NearWall.abs_ev_delPol_le {ι : Type} [Fintype ι] {N : ℕ} (v : ι → Fin N → ℝ) (hv : ∀ τ i, |v τ i| ≤ 1)
    (τ₀ : ι) (a b : Fin N) (hab : a < b) :
    |ev v (delPol ι N)| ≤ |v τ₀ a - v τ₀ b| * 2 ^ Fintype.card (ι × Fin N × Fin N) := by sorry
