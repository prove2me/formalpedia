-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.adjH_tD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:20:07.020401+00:00
-- url     : https://prove2.me/submissions/0fa32c80-1112-40b4-9433-f251175cd598

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_2a.hex_93.Thm_Formalism_L2_SG_Pf_BH_Sw_tD_apply
import Theorems.hex_4d.hex_92.Thm_Formalism_L2_SG_Pf_BH_Sw_dv_tau
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_ed.hex_d8.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_sgn_mul_self
import Theorems.hex_d7.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_tau_tau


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
theorem _root_.solution (x : Fin r → ℂ) : adjH (tD k r x) = -tD k r x := by
  ext i j
  rw [adjH_apply, Matrix.neg_apply, tD_apply, tD_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl, dv_tau]
    calc sgn k r i * -dv k r x i * sgn k r i = -(sgn k r i * sgn k r i) * dv k r x i := by ring
      _ = -dv k r x i := by rw [sgn_mul_self]; ring
  · rw [if_neg (fun h' => h (by rw [← tau_tau i, ← tau_tau j, h'])), if_neg h, star_zero, mul_zero, zero_mul, neg_zero]
end Formalism.L2.SG.Pf.BH.Sw
