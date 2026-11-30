-- Prove2me | Theorems.hex_08.hex_bf.Thm_GlobalTheory_GLm_Cell_entN_bM
-- name    : GlobalTheory.GLm.Cell.entN_bM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:04:35.631118+00:00
-- url     : https://prove2.me/theorems/08bf2c83-9f0a-4774-9a83-021aa0230f13
-- title:
--   Cell: ent N b M
-- statement:
--   The Cell construction uses the ent N b M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L139-L142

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

theorem GlobalTheory.GLm.Cell.entN_bM {p q r s : ℕ} (z : Mt g (p + q)) (z' : Mt g (r + s)) (t : Mt g (p + r)) (t' : Mt g (q + s))
    (E : Fin p → Fin s → ZMod g) {u v : ℕ} (hu : u < p + q + (r + s)) (hv : v < p + q + (r + s)) :
    entN (bM p q r s z z' t t' E) u v = bld p q r (entN z) (entN z') (entN t) (entN t') (entR E) u v := by sorry
