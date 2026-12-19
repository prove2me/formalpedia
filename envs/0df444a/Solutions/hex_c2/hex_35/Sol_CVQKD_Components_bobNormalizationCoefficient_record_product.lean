-- Prove2me | solution 1 for CVQKD.Components.bobNormalizationCoefficient_record_product
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:08.538328+00:00
-- url     : https://prove2.me/submissions/b657c461-288c-4d72-b30f-b8721e45bee8

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_6d.hex_ec.Thm_CVQKD_Components_gaussianDensity_record_product

noncomputable section

section
/-! Optical coefficient products and the exact positive Bob normalization.
All products refer to comparison components and retain the conjugated record. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

private theorem bobNormalization_record_product (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n) :
    Real.pi ^ n * gaussianDensity n (bobVariance Λ) y =
      ∏ i, (Real.pi * gaussianDensity 1 (bobVariance Λ) (recordCopy n y i)) := by
  rw [gaussianDensity_record_product]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
end CVQKD.Components
end

/-! Optical coefficient products and the exact positive Bob normalization.
All products refer to comparison components and retain the conjugated record. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem solution (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    ((Real.sqrt (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y))⁻¹ : ℂ) =
      ∏ i, ((Real.sqrt (Real.pi * gaussianDensity 1 (bobVariance Λ) (recordCopy n y i)))⁻¹ : ℂ) := by
  rw [bobNormalization_record_product, Real.sqrt_prod _ (fun i _ =>
    (bobNormalization_pos Λ hΛ (recordCopy n y i)).le)]
  simp only [Finset.prod_inv_distrib, Complex.ofReal_prod]
