-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.adjH_midP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:13:04.459245+00:00
-- url     : https://prove2.me/submissions/0704b1c4-ce95-4dca-a4fc-5fe66de5d6eb

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_9f.hex_a8.Thm_Formalism_L2_SG_Pf_BH_Sw_mid_tau
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext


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
theorem _root_.solution (Y : Mat k r) : adjH (middlePart Y) = middlePart (adjH Y) := by
  ext i j
  rw [adjH_apply]
  unfold middlePart
  by_cases h : Mid k r i ∧ Mid k r j
  · rw [if_pos ⟨(mid_tau j).2 h.2, (mid_tau i).2 h.1⟩, if_pos h, adjH_apply]
  · rw [if_neg (fun h' => h ⟨(mid_tau i).1 h'.2, (mid_tau j).1 h'.1⟩), if_neg h, star_zero, mul_zero, zero_mul]
end Formalism.L2.SG.Pf.BH.Sw
