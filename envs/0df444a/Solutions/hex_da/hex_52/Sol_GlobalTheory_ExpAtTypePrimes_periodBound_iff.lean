-- Prove2me | solution 1 for GlobalTheory.ExpAtTypePrimes.periodBound_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:16.844487+00:00
-- url     : https://prove2.me/submissions/a54f5acb-dd20-4a1f-af3d-5fc9c6191c52

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_4d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodBoundIff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpAtTypePrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
namespace GlobalTheory.ExpAtTypePrimes
theorem _root_.solution {D : D7} (L : SizeData₂ D) (X : ErrX D) (C1 : ℝ) :
    PeriodBound L X C1 ↔ ∀ (i : Fin 2) (w : LiftErrorLocal.Pl D), LiftErrorLocal.Over D i w → ∀ u : D.what₂.Word,
      D.what₂.places.resChar w ≠ (D.mem u).A.T → ∀ μ : D.what₂.Tup, DV.Used D μ → GlobalTheory.IndefiniteRowSideFullHecke.ColumnAvoidanceConditions.Bound D L X C1 i w u μ := by
  refine forall_congr' fun i => forall_congr' fun w => forall_congr' fun _ => forall_congr' fun u => forall_congr' fun _ =>
    forall_congr' fun μ => forall_congr' fun _ => forall_congr' fun φ => forall_congr' fun _ => forall_congr' fun F =>
    forall_congr' fun _ => exists_congr fun y => and_congr_right fun _ => or_congr_right ?_
  have he : (0 : ℝ) < (D.what₂.places.ramIdx w : ℝ) := by exact_mod_cast D.what₂.places.ramIdx_pos w
  unfold LiftErrorLocal.vG
  rw [le_div_iff₀ he, mul_comm]
  rfl
end GlobalTheory.ExpAtTypePrimes
