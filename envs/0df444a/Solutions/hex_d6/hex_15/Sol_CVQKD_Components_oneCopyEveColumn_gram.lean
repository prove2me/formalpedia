-- Prove2me | solution 1 for CVQKD.Components.oneCopyEveColumn_gram
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:46.102489+00:00
-- url     : https://prove2.me/submissions/1503bb75-4c80-443d-853c-da89da02e8df

import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_c4.hex_60.Thm_CVQKD_Components_actualAliceGivenBob_eq_displacedThermal
import Theorems.hex_58.hex_bb.Thm_CVQKD_Components_displacedThermalOperator_eigen
import Theorems.hex_33.hex_42.Thm_CVQKD_Purification_pureHonestMarginal_inner

noncomputable section

/-! The actual Bob-conditioned one-copy Eve spectrum, transferred through the
countable columns of the actual normalized pure AE vector. Zero-weight columns
are removed before normalization. No equality of full kernel multiplicities
or unitary equivalence of the Alice and Eve spaces is asserted. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) (j k : ℕ) :
    inner ℂ (oneCopyEveColumn Λ y j) (oneCopyEveColumn Λ y k) =
      if j = k then (thermalWeight (conditionalRatio Λ) j : ℂ) else 0 := by
  rw [oneCopyEveColumn, oneCopyEveColumn, ← pureHonestMarginal_inner]
  change inner ℂ (displacement (conditionalDisplacement Λ y) (oneModeBasis k))
    (operator (actualAliceGivenBob Λ y)
      (displacement (conditionalDisplacement Λ y) (oneModeBasis j))) = _
  rw [actualAliceGivenBob_eq_displacedThermal Λ hΛ,
    displacedThermalOperator_eigen (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ),
    inner_smul_right, (displacement (conditionalDisplacement Λ y)).inner_map_map, oneModeBasis_inner]
  by_cases hj : j = k
  · subst j; simp
  · simp [hj, Ne.symm hj]
