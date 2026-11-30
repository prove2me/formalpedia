-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.deriv2_re_eval_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T16:18:55.36269+00:00
-- url     : https://prove2.me/submissions/0a4631c7-cbe5-4075-b09c-d520546529de

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_2a.hex_f3.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensA
import Theorems.hex_af.hex_1d.Thm_ReciprocityTheory_AnForm_P_deriv_re_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology Polynomial Matrix
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (D : ℂ[X]) :
    deriv (deriv (fun s : ℝ => (D.eval (s : ℂ)).re)) 0 = 2 * (D.coeff 2).re := by
  rw [deriv_re_eval, deriv_re_eval]
  simp [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  ring
end ReciprocityTheory.AnForm.P
