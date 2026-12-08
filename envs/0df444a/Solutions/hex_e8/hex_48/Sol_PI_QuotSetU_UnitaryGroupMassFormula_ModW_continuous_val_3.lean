-- Prove2me | solution 3 for PI.QuotSetU.UnitaryGroupMassFormula.ModW.continuous_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:16:06.304503+00:00
-- url     : https://prove2.me/submissions/f0a8c534-a0dc-44d3-b1aa-ad6e24d494e4

import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Definitions.hex_66.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_ModBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.ModW
open PI
variable {m : ℕ}
variable {G : Set (Matrix (Fin m) (Fin m) ℂ)} {hG : IsMatGroup G}
open MG
theorem solution : Continuous (val : MG G hG → MtM m) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold MtM; first | fun_prop | continuity | measurability | simp_all | aesop)
