-- Prove2me | solution 1 for GlobalTheory.KerStd.WordFree.lgN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:03:52.782285+00:00
-- url     : https://prove2.me/submissions/8f186de4-b99e-4458-8bff-f6a9ddd15955

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordFreeNumberLeOrbitBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.InvariantFactorPaths.G7 (lgN)
open Formalism.MainNotions.OrbitPlaces (Pl orbMap orbLoc Ent Shape OrbOK)
open PI.OrbBoundFW
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.WordFree
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.KerStd.WordFree
theorem _root_.solution {p x : ℕ} (hp : 1 < p) {y : ℝ} (hy : 1 ≤ y) (hx : (x : ℝ) ≤ y) :
    (lgN p x : ℝ) ≤ Real.logb p y + 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  unfold lgN
  split_ifs with h0
  · have := Real.logb_nonneg hp1 hy
    push_cast
    linarith
  · push_cast
    have h1 : (p : ℝ) ^ (Nat.log p x) ≤ y := by
      refine le_trans ?_ hx
      exact_mod_cast Nat.pow_log_le_self p h0
    have h2 : ((Nat.log p x : ℕ) : ℝ) ≤ Real.logb p y := by
      rw [Real.le_logb_iff_rpow_le hp1 (by linarith), Real.rpow_natCast]
      exact h1
    linarith
end GlobalTheory.KerStd.WordFree
