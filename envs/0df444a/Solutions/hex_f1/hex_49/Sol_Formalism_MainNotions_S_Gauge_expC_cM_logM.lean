-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.expC_cM_logM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:40:34.004883+00:00
-- url     : https://prove2.me/submissions/12f0cc6f-abf7-420f-95aa-034fdf8f6ece

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Theorems.hex_d1.hex_c3.Thm_Formalism_MainNotions_S_Gauge_logM_inG
import Theorems.hex_ee.hex_22.Thm_Formalism_MainNotions_S_Gauge_linT_cM
import Theorems.hex_b5.hex_ea.Thm_Formalism_MainNotions_S_Gauge_inUJ_uMat
import Theorems.hex_97.hex_67.Thm_Formalism_MainNotions_S_Gauge_of_thetaExp
import Theorems.hex_9b.hex_39.Thm_Formalism_MainNotions_S_Gauge_uMat_expC
import Theorems.hex_db.hex_79.Thm_Formalism_MainNotions_S_Gauge_uMat_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution {ε : Fin n → Bool} {g : Formalism.REAL.UJ ε} (hg : uMat g ∈ tOne ε) :
    expC ε (cM ε (logM n (uMat g))) = g := by
  obtain ⟨hG, hE⟩ := logM_inG hg (inUJ_uMat g)
  apply uMat_inj
  rw [uMat_expC, of_thetaExp, linT_cM hG, hE]
end Formalism.MainNotions.S.Gauge
