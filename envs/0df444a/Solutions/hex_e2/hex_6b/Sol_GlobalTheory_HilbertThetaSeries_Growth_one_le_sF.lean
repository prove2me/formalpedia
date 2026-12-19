-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.Growth.one_le_sF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T16:53:48.460151+00:00
-- url     : https://prove2.me/submissions/754b26be-391b-4efa-8c72-b1febab5a746

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_53.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertModerateGrowthUnnormalizedSlash
import Theorems.hex_35.hex_73.Thm_GlobalTheory_HilbertThetaSeries_Growth_sq_norm_coe
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_89.hex_fe.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_im_pos
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.Growth
open UpperHalfPlane hiding I
namespace GlobalTheory.HilbertThetaSeries.Growth
theorem _root_.solution (w : ℍ) : 1 ≤ sF w := by
  have him := w.im_pos
  rw [sF, le_div_iff₀ him, one_mul, sq_norm_coe]
  nlinarith [sq_nonneg w.re, sq_nonneg (w.im - 1)]
end GlobalTheory.HilbertThetaSeries.Growth
