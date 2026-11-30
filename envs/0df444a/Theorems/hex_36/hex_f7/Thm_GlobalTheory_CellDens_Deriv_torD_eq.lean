-- Prove2me | Theorems.hex_36.hex_f7.Thm_GlobalTheory_CellDens_Deriv_torD_eq
-- name    : GlobalTheory.CellDens.Deriv.torD_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:40:53.158251+00:00
-- url     : https://prove2.me/theorems/36f70dc2-76f5-52d7-8967-a1b72f779dcf
-- title:
--   Deriv: tor D eq
-- statement:
--   The Deriv construction uses the tor D eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L101-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L101-L102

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

theorem GlobalTheory.CellDens.Deriv.torD_eq (k r : ℕ) (x : Fin r → ℂ) : torD k r x = Matrix.diagonal fun j => torD k r x j j := by sorry
