-- Prove2me | solution 1 for CVQKD.Discrete.tiltEffect_injective
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:36:34.870933+00:00
-- url     : https://prove2.me/submissions/05b4267d-fe1d-4d67-8bf5-6860a2773464

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Theorems.hex_a3.hex_21.Thm_CVQKD_Discrete_bargmann_tilt

noncomputable section

/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    Function.Injective (tiltEffect d w g) := by
  intro u v huv
  apply bargmann_ext
  intro z
  have hd' := Complex.ofReal_ne_zero.mpr hd.pos.ne'
  have he := congrArg (bargmann ((d : ℂ) * z - conj w)) huv
  rw [bargmann_tilt hd, bargmann_tilt hd, sub_add_cancel, mul_div_cancel_left₀ _ hd'] at he
  exact mul_left_cancel₀ (div_ne_zero (Complex.exp_ne_zero _) hd') he
