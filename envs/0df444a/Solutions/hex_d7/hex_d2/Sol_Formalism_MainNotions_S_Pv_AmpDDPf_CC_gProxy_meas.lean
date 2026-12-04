-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.CC.gProxy_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:20:50.549183+00:00
-- url     : https://prove2.me/submissions/9ff3793b-a438-4e76-a71b-4b1e2bbe3129

import Definitions.hex_3f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_GrowthSide
import Definitions.hex_48.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_CellConvergence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf.CC
theorem _root_.solution (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (b : ℝ) :
    Measurable (gProxy (k := k) (r := r) γ b) := by
  unfold gProxy
  apply Measurable.pow_const
  apply Continuous.measurable
  unfold Formalism.FourierDecayAlt.B.gN
  fun_prop
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
