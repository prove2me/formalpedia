-- Prove2me | solution 1 for crouzeixPolynomialAuxiliaryIntegrand_contourIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:05:29.712625+00:00
-- url     : https://prove2.me/submissions/9b753d6c-7207-4499-9dea-1e89291b5485

import Definitions.hex_c9.hex_c3.Def_Operator_Crouzeix_ContourIntegral
import Definitions.hex_90.hex_f9.Def_Operator_Crouzeix_SmoothApprox
import Definitions.hex_bd.hex_0b.Def_Operator_NumericalRange_Bounded
import Definitions.hex_61.hex_2e.Def_Operator_SpectralSet_SpectrumInNR
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Definitions.hex_77.hex_fd.Def_Operator_Crouzeix_AuxOperator
import Theorems.hex_d8.hex_f2.Thm_crouzeixAuxiliaryIntegrand_contourIntegrable

set_option autoImplicit false
open Complex Set spectrum
open scoped InnerProductSpace Real Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution [CompleteSpace E]
    (A : E →L[ℂ] E) (Omega : SmoothJordanDomain) (p : Polynomial ℂ)
    (hOmega : closure (numericalRange A) ⊆ Omega.carrier) :
    ContourIntegrable (fun z => star (Polynomial.eval z p) • resolvent A z)
      Omega.boundaryParam := by
  exact crouzeixAuxiliaryIntegrand_contourIntegrable A Omega
    (fun z => star (Polynomial.eval z p)) hOmega p.continuous.star.continuousOn
