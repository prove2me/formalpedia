-- Prove2me | Theorems.hex_48.hex_9e.Thm_GlobalTheory_GLm_Cell_coe_conj
-- name    : GlobalTheory.GLm.Cell.coe_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:34:53.810512+00:00
-- url     : https://prove2.me/theorems/489e0a0d-f057-5f56-9ac2-906c71e7f5e5
-- title:
--   Cell: coe conj
-- statement:
--   The Cell construction uses the coe conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L65-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L65-L93

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.Cell.coe_conj (a c i n : ℕ) (ha : i ≤ a) (hc : i ≤ c) (hn : a + c ≤ n + i) (x : Gn g n) :
    (((wI g a c i n)⁻¹ * x * wI g a c i n : Gn g n) : Mt g n) = cj a c i (x : Mt g n) := by sorry
