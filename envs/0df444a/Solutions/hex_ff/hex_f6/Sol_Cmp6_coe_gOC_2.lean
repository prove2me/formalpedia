-- Prove2me | solution 2 for Cmp6.coe_gOC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:09.914216+00:00
-- url     : https://prove2.me/submissions/ab62e88a-f858-4b7d-8a40-8e674d7dc99a

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Formalism.BasicNotions.Loc (GQ)
open Cmp6
variable (l : ℕ) [Fact l.Prime]
theorem solution (g : GQ l) (x : OC l) :
    ((gOC l g x : OC l) : ℂ_[l]) = galCp (Formalism.Per6.toBot g) (x : ℂ_[l]) := by 
  rfl
