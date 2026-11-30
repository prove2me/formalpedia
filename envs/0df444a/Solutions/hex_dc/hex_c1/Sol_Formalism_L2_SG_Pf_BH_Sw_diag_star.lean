-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.diag_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:53:03.031046+00:00
-- url     : https://prove2.me/submissions/f376865d-f23d-4c22-88e7-f57ade39b8ae

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_ed.hex_d8.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_sgn_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.Sw
theorem _root_.solution {Y : Mat k r} (hadj : adjH Y = -Y) (i : Fin (2 * r + k + 1)) :
    Y i i = -star (Y (tau k r i) (tau k r i)) := by
  have h := congrFun (congrFun hadj i) i
  rw [adjH_apply, Matrix.neg_apply] at h
  have hs : sgn k r i * star (Y (tau k r i) (tau k r i)) * sgn k r i = star (Y (tau k r i) (tau k r i)) := by
    calc sgn k r i * star (Y (tau k r i) (tau k r i)) * sgn k r i
        = (sgn k r i * sgn k r i) * star (Y (tau k r i) (tau k r i)) := by ring
      _ = star (Y (tau k r i) (tau k r i)) := by rw [sgn_mul_self, one_mul]
  rw [hs] at h
  rw [h, neg_neg]
end Formalism.L2.SG.Pf.BH.Sw
