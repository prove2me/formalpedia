-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_monomial_eq_X_pow_d0c3bcb9fbf3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:59:51.525132+00:00
-- url     : https://prove2.me/submissions/dd4b4d03-d6bc-4bbd-b36e-06bd6cc695d6

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
import Theorems.hex_d1.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_X_pow_mul_C_pow_ef7dd26714a3
import Theorems.hex_6a.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_X_pow_mul_C_96ff492ece9d
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (R : Type*) [CommRing R]
variable {ι R}
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (W : Ideal (MRing ι R)) (d : (Σ k, segreIdx ι k) →₀ ℕ) (r : R) :
    segreLiftMap ι R W (monomial d r) = Polynomial.X ^ Finsupp.weight (segreTDeg ι) d *
      Polynomial.C (Ideal.Quotient.mk W (segreFlat ι R (monomial d r))) := by
  simp only [segreLiftMap, segreFlat, aeval_monomial, segreLiftVal_eq_X_pow_mul_C, Finsupp.prod,
    Finsupp.weight_apply, Finsupp.sum, map_mul, map_prod, map_pow, smul_eq_mul,
    Polynomial.algebraMap_apply, Ideal.Quotient.mk_algebraMap]
  exact prod_X_pow_mul_C_pow _ _ _ _ _
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
