-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.bruhatHaar_of_iterGauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:03:51.751656+00:00
-- url     : https://prove2.me/submissions/66b9d2f2-ee47-4d52-9586-55b2ca520e6c

import Mathlib
import Definitions.hex_8f.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHB
import Definitions.hex_bc.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHRA
import Definitions.hex_59.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBH
import Theorems.hex_ba.hex_9d.Thm_Formalism_L2_SG_Pf_BH_bruhatHaar_of
import Theorems.hex_5e.hex_56.Thm_Formalism_L2_SG_Pf_BH_rhsLim_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.BH
theorem _root_.solution (hI : IterGauge) (hS : GaugeShift) (hW : Sandwich) (hV : VolLim) : BruhatHaar :=
  bruhatHaar_of hI hS (rhsLim_of hW hV)
end Formalism.L2.SG.Pf.BH
