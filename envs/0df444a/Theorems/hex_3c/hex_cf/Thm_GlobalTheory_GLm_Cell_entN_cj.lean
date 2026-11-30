-- Prove2me | Theorems.hex_3c.hex_cf.Thm_GlobalTheory_GLm_Cell_entN_cj
-- name    : GlobalTheory.GLm.Cell.entN_cj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:08:12.416019+00:00
-- url     : https://prove2.me/theorems/3ccfdbf9-6744-52bb-a3a0-b024bf0b98e9
-- title:
--   Cell: ent N cj
-- statement:
--   The Cell construction uses the ent N cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L61-L63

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

theorem GlobalTheory.GLm.Cell.entN_cj (a c i : ℕ) {n : ℕ} (M : Mt g n) {u v : ℕ} (hu : u < n) (hv : v < n) :
    entN (cj a c i M) u v = entN M (sigI a c i u) (sigI a c i v) := by sorry
