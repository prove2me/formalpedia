-- Prove2me | solution 1 for Eden.fderiv_planarVectorY_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:25:49.751865+00:00
-- url     : https://prove2.me/submissions/d7b45797-5ec6-44aa-83b4-12b49d7ae04f

import Definitions.hex_53.hex_29.Def_Eden_CartesianDerivative
import Mathlib.LinearAlgebra.Trace
import Definitions.hex_bc.hex_e1.Def_Eden_VectorFieldDerivative
import Theorems.hex_b5.hex_0f.Thm_Eden_hasDerivAt_q
import Theorems.hex_55.hex_59.Thm_Eden_deriv_q
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.evolution_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_origin
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time



set_option autoImplicit true
noncomputable section
open Eden
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {p : E}
namespace Eden
theorem _root_.solution (Ω : ℝ)
    (hf : HasFDerivAt f f' p) (hg : HasFDerivAt g g' p) (v : E) :
    fderiv ℝ (fun u => q (f u ^ 2 + g u ^ 2) * g u + Ω * f u) p v =
      q (f p ^ 2 + g p ^ 2) * g' v +
        2 * deriv q (f p ^ 2 + g p ^ 2) * (f p * f' v + g p * g' v) * g p + Ω * f' v := by
  have hr := (hf.pow 2).add (hg.pow 2)
  have hq := (hasDerivAt_q (f p ^ 2 + g p ^ 2)).comp_hasFDerivAt p hr
  have h := (hq.mul hg).add (hf.const_mul Ω)
  change HasFDerivAt (fun u => q (f u ^ 2 + g u ^ 2) * g u + Ω * f u) _ p at h
  rw [h.fderiv, deriv_q]
  simp [smul_eq_mul]
  ring
end Eden
