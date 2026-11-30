-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.avg_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:50:04.684319+00:00
-- url     : https://prove2.me/submissions/8df5d23a-26c2-48a4-b891-8fb538040e9e

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_d8.hex_77.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_support_subR
import Theorems.hex_21.hex_af.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_expand
import Theorems.hex_7f.hex_0b.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_toMK_mul
import Theorems.hex_bb.hex_b0.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_integrable_coeff
import Theorems.hex_76.hex_cd.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_coeff_avg
import Theorems.hex_fa.hex_ad.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_coeff_subR_sum
import Theorems.hex_0a.hex_27.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_subR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
variable (ε : Fin m → Bool)
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (P : PX m n) (kv : Formalism.REAL.KG ε) : subR (Formalism.REAL.toMK kv) (avg ε P) = avg ε P := by
  ext t
  have h1 : coeff t (subR (Formalism.REAL.toMK kv) (avg ε P)) = ∫ k, coeff t (subR (Formalism.REAL.toMK kv)
      (subR (gK ε k) P)) ∂(Formalism.REAL.muK ε) := by
    unfold avg
    rw [coeff_subR_sum]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun s _ => (integrable_coeff ε P s).mul_const _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only
    conv_rhs => rw [expand (subR (gK ε k) P) P.totalDegree (support_subR _ P)]
    rw [coeff_subR_sum]
  rw [h1, coeff_avg]
  simp_rw [subR_subR]
  have h2 : ∀ k : Formalism.REAL.KG ε, gK ε k * Formalism.REAL.toMK kv = gK ε (kv⁻¹ * k) := by
    intro k
    simp only [gK]
    rw [mul_inv_rev, inv_inv, toMK_mul]
  simp_rw [h2]
  exact integral_mul_left_eq_self (fun k => coeff t (subR (gK ε k) P)) kv⁻¹
end PositivityTheory.Rg.Sw.FFTSteps.CA
