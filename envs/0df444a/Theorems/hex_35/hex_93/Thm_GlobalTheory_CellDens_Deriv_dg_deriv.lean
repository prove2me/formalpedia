-- Prove2me | Theorems.hex_35.hex_93.Thm_GlobalTheory_CellDens_Deriv_dg_deriv
-- name    : GlobalTheory.CellDens.Deriv.dg_deriv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:41:13.703773+00:00
-- url     : https://prove2.me/theorems/359318ee-034a-5a89-9a41-c8e31b6d6a0a
-- title:
--   Deriv: dg deriv
-- statement:
--   The Deriv construction uses the dg deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L77-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L77-L99

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSumma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.Deriv

theorem GlobalTheory.CellDens.Deriv.dg_deriv (k r : ℕ) (j : Fin (2 * r + k + 1)) :
    ∃ D : (Fin r → ℂ) →L[ℝ] ℂ,
      HasStrictFDerivAt (fun x : Fin r → ℂ => dg k r (fun a => 1 + x a) j) D 0 ∧
      ∀ x, D x = torD k r x j j := by sorry
