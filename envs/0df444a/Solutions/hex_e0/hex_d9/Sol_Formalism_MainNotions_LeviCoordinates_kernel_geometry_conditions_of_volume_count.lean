-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.kernel_geometry_conditions_of_volume_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:38:22.763451+00:00
-- url     : https://prove2.me/submissions/c6d5ca44-86ef-4279-b873-e32d03f3b959

import Definitions.hex_56.hex_b4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfTriangleInequality
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
import Definitions.hex_cc.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionStatementOfEnd
import Definitions.hex_7b.hex_09.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FormalDegreeOfSchurOrth
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Definitions.hex_44.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelGeometryConditionsOfVolumeCount
import Theorems.hex_6e.hex_58.Thm_Formalism_HermitianLatticeCounting_Final_S7_threshHead
import Theorems.hex_2b.hex_84.Thm_Formalism_MainNotions_BridgeLemma_gap_thresholds_of_height_bound
import Theorems.hex_ce.hex_7e.Thm_Formalism_MainNotions_LeviCoordinates_RegData_of_HypB
import Theorems.hex_ff.hex_1e.Thm_Formalism_MainNotions_LeviCoordinates_adelic_unimodular_of_finite_covolume
import Theorems.hex_37.hex_29.Thm_Formalism_MainNotions_LeviCoordinates_kernel_diagonal_of_triangle_inequality
import Theorems.hex_32.hex_25.Thm_Formalism_MainNotions_LeviCoordinates_regularRep_measurable_of_finite_volume
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution : ∃ C₃ : ℝ, ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A C cb cε Cv Cd Cq : ℝ), 1 ≤ n₀ → C₃ ≤ C →
    adm2 D → DiscreteSeriesDecayBound D → LocalProjectorRealPlace D → DistTri → VolumeCountGeometryConditions n₀ A C cb cε Cv Cd Cq → StepsG'' n₀ A C cb cε Cv Cd Cq := by
  obtain ⟨Ch, -, hH⟩ := Formalism.HermitianLatticeCounting.Final.S7.threshHead 363
  refine ⟨Ch, fun D n₀ A C cb cε Cv Cd Cq hn hC h2 hdec hloc htri hS X hX => ?_⟩
  obtain ⟨hV, hcnt, hG⟩ := hS X hX
  obtain ⟨t1, t2⟩ := gap_thresholds_of_height_bound hH X hn hC hX
  have hd := RegData_of_HypB X hX.1
  have hu := adelic_unimodular_of_finite_covolume X hd hV
  exact ⟨regularRep_measurable_of_finite_volume X hd hV,
    kernel_diagonal_of_triangle_inequality D h2 hdec hloc X hX.1 (le_trans hn hX.1.1.1) t1 t2 hu htri hcnt, hV, hG⟩
end Formalism.MainNotions.LeviCoordinates
