-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.majorant_y
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:47:10.804609+00:00
-- url     : https://prove2.me/submissions/559c0610-cd37-481c-9f53-c70c9e5f4de9

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_fa.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionCriticalPoints
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_ff.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourierUniquenessMirabolic
import Definitions.hex_d3.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CuspidalIrreducibleSubrep
import Definitions.hex_69.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionDerivatives
import Theorems.hex_84.hex_e1.Thm_Formalism_FourierDecayAlt_P_PhaseFunctionDerivatives_c_general
import Theorems.hex_48.hex_ea.Thm_Formalism_FourierDecayAlt_P_G5_muPi_eq
import Theorems.hex_40.hex_9d.Thm_Formalism_FourierDecayAlt_P_G7_finrank_pi
import Theorems.hex_ae.hex_f2.Thm_Formalism_FourierDecayAlt_P_G7_muPi_eq
import Theorems.hex_46.hex_0a.Thm_Formalism_FourierDecayAlt_P_dimension_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.G
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.G.MajorantY := by
  intro m E' β
  have hfr : (Module.finrank ℝ (UT (m + 2) → ℂ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
    rw [G7.finrank_pi, (dimension_count (m + 2)).1]
    push_cast [Nat.add_sub_cancel]
    simp
  have h := PhaseFunctionDerivatives.c_general (volume : Measure (UT (m + 2) → ℂ))
    ((Real.toNNReal (‖β‖ / (2 * Real.pi))) ^ Fintype.card (UT (m + 2))) E'
  rw [hfr, ← G7.muPi_eq] at h
  exact h
end Formalism.FourierDecayAlt.P
