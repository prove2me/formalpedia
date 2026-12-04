-- Prove2me | Theorems.hex_36.hex_3d.Thm_GlobalTheory_LatticeDuality_mem_int_iff
-- name    : GlobalTheory.LatticeDuality.mem_int_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:30:58.170568+00:00
-- url     : https://prove2.me/theorems/363d3f72-f650-50f0-90cd-02e04e546848
-- title:
--   Lattice Duality: mem int iff
-- statement:
--   The Lattice Duality construction uses the mem int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualIntegralPreimageLeSumTransposeImage.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualIntegralPreimageLeSumTransposeImage.lean#L11-L11

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormDiscreteValuationFieldStatement
import Definitions.hex_78.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIntegralPreimageLeSumTransposeImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.LatticeDuality
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.LatticeDuality.mem_int_iff (a : L) : a ∈ Formalism.UG.intL L ↔ Valued.v a ≤ 1 := by sorry
