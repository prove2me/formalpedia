-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.w0Sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:13:01.52639+00:00
-- url     : https://prove2.me/submissions/ae587d8b-3dda-4334-94e6-98b792842431

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_75.hex_1d.Thm_Formalism_L2_SG_Pf_BH_Sw_long_weyl_element_apply
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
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
theorem _root_.solution : LongWeylElementSquare := by
  intro k r
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (tau k r j)]
  · rw [long_weyl_element_apply, long_weyl_element_apply, if_pos rfl, mul_one, Matrix.one_apply]
    by_cases h : i = j
    · rw [if_pos (by rw [h, tau_tau]), if_pos h]
    · rw [if_neg (fun h' => h (by rw [h', tau_tau])), if_neg h]
  · intro m _ hm
    rw [long_weyl_element_apply m j, if_neg hm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.L2.SG.Pf.BH.Sw
