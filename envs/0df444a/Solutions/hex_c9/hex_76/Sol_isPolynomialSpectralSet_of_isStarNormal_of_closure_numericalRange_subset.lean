-- Prove2me | solution 1 for isPolynomialSpectralSet_of_isStarNormal_of_closure_numericalRange_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:58:18.076831+00:00
-- url     : https://prove2.me/submissions/ae487585-6184-47fa-b50b-9edf30fa0887

import Definitions.hex_d0.hex_86.Def_Operator_Crouzeix_NormalPolynomialBound
import Definitions.hex_9d.hex_cc.Def_Operator_Crouzeix_SpectralSetMonotone
import Definitions.hex_47.hex_e9.Def_Operator_NumericalRange_RadiusAffine
import Definitions.hex_a4.hex_46.Def_Operator_Crouzeix_SpectralSetSuperset
import Theorems.hex_97.hex_90.Thm_IsKPolynomialSpectralSet_mono_set
import Theorems.hex_76.hex_a5.Thm_IsPolynomialSpectralSet_mono_set
import Theorems.hex_27.hex_a3.Thm_isPolynomialSpectralSet_closure_numericalRange_of_isStarNormal


set_option autoImplicit false
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) [IsStarNormal A]
    {K : Set ℂ} (hK : IsCompact K)
    (hsub : closure (numericalRange A) ⊆ K) :
    IsPolynomialSpectralSet A K :=
  (isPolynomialSpectralSet_closure_numericalRange_of_isStarNormal A).mono_set
    hsub hK
