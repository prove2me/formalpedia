-- Prove2me | solution 1 for CVQKD.Components.thermalParameterProduct_one_sub_ratios
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:33.241321+00:00
-- url     : https://prove2.me/submissions/382e54df-f28a-4a30-8c22-a27c8debe362

import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

noncomputable section

/-! Exact algebra for the prescribed, unsorted symplectic parameters.
No division by correlation, squeezing, a thermal ratio or a spectral gap. -/
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    thermalParameterProduct Λ * (1 - unconditionalFirstRatio Λ * unconditionalSecondRatio Λ) =
      2 * spectralDiscriminant Λ := by
  have h₁ : symplecticFirst Λ + 1 ≠ 0 := by linarith [symplecticFirst_one_le Λ hΛ]
  have h₂ : symplecticSecond Λ + 1 ≠ 0 := by linarith [symplecticSecond_one_le Λ hΛ]
  rw [← symplecticFirst_add_second]
  unfold thermalParameterProduct unconditionalFirstRatio unconditionalSecondRatio thermalRatio
  field_simp [h₁, h₂]
  ring
