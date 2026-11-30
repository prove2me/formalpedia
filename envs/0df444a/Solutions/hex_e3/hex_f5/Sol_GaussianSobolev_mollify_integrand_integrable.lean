-- Prove2me | solution 1 for GaussianSobolev.mollify_integrand_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:30.290337+00:00
-- url     : https://prove2.me/submissions/16c7679e-b994-4fe7-8bb5-18ad5382b2c3

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_97.hex_39.Thm_GaussianSobolev_stdMollifierPi_contDiff
import Theorems.hex_45.hex_df.Thm_GaussianSobolev_stdMollifierPi_hasCompactSupport


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} (hf_cont : Continuous f)
    {ε : ℝ} (hε : 0 < ε) (x : E n) :
    Integrable (fun y => f (x - y) * stdMollifierPi n ε y) volume := by
  have hf_sub_cont : Continuous (fun y => f (x - y)) := hf_cont.comp (continuous_sub_left x)
  have hprod_cont : Continuous (fun y => f (x - y) * stdMollifierPi n ε y) :=
    hf_sub_cont.mul (stdMollifierPi_contDiff hε).continuous
  have hprod_supp : HasCompactSupport (fun y => f (x - y) * stdMollifierPi n ε y) :=
    (stdMollifierPi_hasCompactSupport hε).mul_left
  exact hprod_cont.integrable_of_hasCompactSupport hprod_supp
end GaussianSobolev
