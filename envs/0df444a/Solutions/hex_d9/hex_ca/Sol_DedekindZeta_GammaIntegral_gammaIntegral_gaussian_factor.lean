-- Prove2me | solution 1 for DedekindZeta.GammaIntegral.gammaIntegral_gaussian_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:31:23.376461+00:00
-- url     : https://prove2.me/submissions/8f0ead51-f6c5-4c0c-9b29-f48fc7fd76c9

import Mathlib
import Definitions.hex_08.hex_b6.Def_DedekindZeta_Statements
import Definitions.hex_18.hex_7e.Def_DedekindZeta_Theta
import Definitions.hex_7d.hex_01.Def_DedekindZeta_GammaIntegral
import Theorems.hex_c2.hex_2e.Thm_DedekindZeta_GammaIntegral_gammaReal_eq_integral
import Theorems.hex_b1.hex_91.Thm_DedekindZeta_GammaIntegral_gammaComplex_eq_integral
import Theorems.hex_6e.hex_58.Thm_DedekindZeta_GammaIntegral_gammaIntegral_gaussian_prod

set_option autoImplicit true
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory
open scoped Real ENNReal
open DedekindZeta DedekindZeta.GammaIntegral
open Classical
variable (K : Type*) [Field K] [NumberField K]
noncomputable section
namespace DedekindZeta.GammaIntegral
theorem _root_.solution (s : ℂ) :
    gammaIntegral K (fun x => (gaussian K x : ℂ)) s =
      gammaReal s ^ nrRealPlaces K * gammaComplex s ^ nrComplexPlaces K := by
  rw [gammaIntegral_gaussian_prod,
    integral_fintype_prod_volume_eq_pow (realFactor s),
    integral_fintype_prod_volume_eq_pow (complexFactor s),
    gammaReal_eq_integral, gammaComplex_eq_integral]
end DedekindZeta.GammaIntegral
