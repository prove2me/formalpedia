-- Prove2me | solution 1 for Cmp6.tiltMap_gOC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:20:38.122506+00:00
-- url     : https://prove2.me/submissions/852de44e-2210-4a45-82eb-eec24175e765

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
import Theorems.hex_ff.hex_f6.Thm_Cmp6_coe_gOC
import Theorems.hex_c3.hex_d9.Thm_PositivityTheory_LocInh_galT_ext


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
namespace Cmp6
theorem _root_.solution (g : GQ l) : Reformulated.AutPerF.Tilt.map l (gOC l g) = PositivityTheory.LocInh.galT g := by
  refine RingHom.ext fun x => (PositivityTheory.LocInh.galT_ext fun n y hy => ⟨gOC l g y, coe_gOC l g y, ?_⟩).symm
  rw [Reformulated.AutPerF.Tilt.coeff_map, hy, Ideal.quotientMap_mk]
end Cmp6
