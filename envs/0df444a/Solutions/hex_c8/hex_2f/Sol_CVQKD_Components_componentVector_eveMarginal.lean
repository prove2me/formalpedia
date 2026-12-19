-- Prove2me | solution 1 for CVQKD.Components.componentVector_eveMarginal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:36.330344+00:00
-- url     : https://prove2.me/submissions/e4eb1e50-89c1-486b-aa17-05100ba54600

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_59.hex_f9.Def_CVQKD_Heterodyne_RecordedMeasure
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_74.hex_10.Thm_CVQKD_Purification_pureMarginal_eq_volumeDensityIntegral

noncomputable section

section
/-! The literal successive Bob/Alice density integrals equal the full opposite
marginal of the original component ket. All honest records and Eve are retained. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem eveMarginal_eq_jointDensityIntegral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    eveMarginal n Λ = densityIntegral (componentDensity n Set.univ Λ) (volume.prod volume) := by
  have hi : Integrable (componentDensity n Set.univ Λ) (volume.prod volume) :=
    componentDensity_integrable_records n MeasurableSet.univ Λ
  apply operator_injective
  rw [eveMarginal, densityIntegral_operator (bobDensity_integrable n hn Λ hΛ)
      (Filter.Eventually.of_forall (bobDensity_positive n hn Λ hΛ)),
    densityIntegral_operator hi (Filter.Eventually.of_forall (componentDensity_positive n Set.univ Λ))]
  simp only [ambientIntegral]
  rw [integral_prod_symm _ (ambient_integrable hi)]
  apply integral_congr_ae
  filter_upwards [] with y
  exact densityIntegral_operator (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Filter.Eventually.of_forall fun x => componentDensity_positive n Set.univ Λ (x,y))
end CVQKD.Components
end

/-! The literal successive Bob/Alice density integrals equal the full opposite
marginal of the original component ket. All honest records and Eve are retained. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    pureEveMarginal (componentVector n Λ) = eveMarginal n Λ := by
  have hi : Integrable (componentDensity n Set.univ Λ) (volume.prod volume) :=
    componentDensity_integrable_records n MeasurableSet.univ Λ
  rw [eveMarginal_eq_jointDensityIntegral n hn Λ hΛ, pureMarginal_eq_volumeDensityIntegral]
  apply operator_injective
  rw [map_smul, densityIntegral_operator (opticalPureColumns_integrable_volume (componentVector n Λ))
      (Filter.Eventually.of_forall fun _ => rankOneHermitian_positive _),
    densityIntegral_operator hi
      (Filter.Eventually.of_forall (componentDensity_positive n Set.univ Λ))]
  simp only [ambientIntegral]
  simp_rw [componentDensity_eq_retainedVector, Set.indicator_univ, map_smul]
  rw [integral_smul]
  simp only [ABModes, Fintype.card_prod, Fintype.card_fin, mul_comm n 2]
  congr 1
  exact ((recordAmplitude_measurePreserving n).integral_comp
    (recordAmplitudeMeasurableEquiv n).measurableEmbedding
    (fun α => operator (rankOneHermitian (eveBra (opticalCoherent α) (componentVector n Λ))))).symm
