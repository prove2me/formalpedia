-- Prove2me | Theorems.hex_00.hex_77.Thm_GlobalTheory_MeanTop_le_two_mul_ediv
-- name    : GlobalTheory.MeanTop.le_two_mul_ediv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:54:58.250081+00:00
-- url     : https://prove2.me/theorems/0077164a-2fc5-4308-9a78-a50548d657ba
-- title:
--   Mean Top: le two mul ediv
-- statement:
--   The Mean Top construction uses the le two mul ediv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedWeightGapsBlockAndBar.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedWeightGapsBlockAndBar.lean#L9-L16

import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_37.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightGapsBlockAndBar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField GlobalTheory.MeanTop
open GlobalTheory GlobalTheory.MeanTop

theorem GlobalTheory.MeanTop.le_two_mul_ediv {x m T h : ℤ} (hm : 0 < m) (hT : 4 * m ≤ 5 * T) (hh : 0 ≤ h)
    (hx : 3 * h ≤ 4 * (x - m)) : h ≤ 2 * T * (x / m) := by sorry
