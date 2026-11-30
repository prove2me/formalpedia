-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B6.conjugated_pair_continuous_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T16:50:39.000834+00:00
-- url     : https://prove2.me/submissions/508547ad-e777-4534-930f-d5e8e0f89e04

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Theorems.hex_72.hex_09.Thm_Formalism_FourierDecayAlt_P_B6_inv_continuousOn
import Theorems.hex_c4.hex_ec.Thm_Formalism_FourierDecayAlt_P_B6_Nset_sub
import Theorems.hex_65.hex_e1.Thm_Formalism_FourierDecayAlt_P_B6_UWset_sub
import Theorems.hex_70.hex_a8.Thm_Formalism_FourierDecayAlt_P_B6_continuous_first_coordinate_matrix
import Theorems.hex_f2.hex_df.Thm_Formalism_FourierDecayAlt_P_B6_continuous_matrix_coordinate_projection
import Theorems.hex_e9.hex_bf.Thm_Formalism_FourierDecayAlt_P_B6_continuous_third_coordinate
import Theorems.hex_68.hex_3f.Thm_Formalism_FourierDecayAlt_P_B6_continuous_fourth_coordinate
import Theorems.hex_a0.hex_3f.Thm_Formalism_FourierDecayAlt_P_B6_continuousOn_matrix_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
variable {D : RealPlaceData k r Wp Wq} {Ξ : Mat k r → NNReal} {α : ℝ}
namespace Formalism.FourierDecayAlt.P.B6
theorem _root_.solution (D : RealPlaceData k r Wp Wq) (g : Mat k r) :
    ContinuousOn (fun p : SS k r => sgs p g) {p | D.inSS p} := by
  unfold sgs
  have i1 : ContinuousOn (fun p : SS k r => (Matrix.of p.1.1 : Mat k r)⁻¹) {p | D.inSS p} :=
    (inv_continuousOn k r).comp continuous_first_coordinate_matrix.continuousOn (fun p hp => UWset_sub _ _ _ hp.1)
  have i2 : ContinuousOn (fun p : SS k r => (Matrix.of p.1.2 : Mat k r)⁻¹) {p | D.inSS p} :=
    (inv_continuousOn k r).comp continuous_matrix_coordinate_projection.continuousOn (fun p hp => Nset_sub _ _ hp.2.1)
  exact continuousOn_matrix_mul (continuousOn_matrix_mul (continuousOn_matrix_mul (continuousOn_matrix_mul i1 i2)
    continuousOn_const) continuous_fourth_coordinate.continuousOn) continuous_third_coordinate.continuousOn
end Formalism.FourierDecayAlt.P.B6
