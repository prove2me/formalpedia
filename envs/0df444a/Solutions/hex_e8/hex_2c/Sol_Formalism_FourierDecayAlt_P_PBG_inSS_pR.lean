-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.inSS_pR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:52:04.221814+00:00
-- url     : https://prove2.me/submissions/f42169b0-e29a-4686-b41c-a30cdd9591b5

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_af.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothWordsAll
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_da.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDomainMeasurable
import Definitions.hex_f7.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLevelMinors
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JacquetRaisingOperator
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Theorems.hex_7e.hex_93.Thm_Formalism_FourierDecayAlt_P_C2x7_one_mem_UW
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_0f.hex_09.Thm_Formalism_FourierDecayAlt_P_TBBx2_one_mem_UW
import Theorems.hex_ef.hex_10.Thm_Formalism_FourierDecayAlt_Q_TPresMain_one_mem_UW
import Theorems.hex_81.hex_b6.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_one
import Theorems.hex_57.hex_79.Thm_PI_PolynomialProperness_one_mem_UW
import Theorems.hex_1c.hex_5d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_one_mem_UW
import Theorems.hex_7e.hex_28.Thm_PI_StabPairs_Conv_one_mem_UW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.ChartIntegralLocal Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (Bs : RealPlaceData k r Wp Wq) {ξ : Mt k r × Mt k r} (h : InR Bs ξ) : Bs.inSS (pR ξ) := by
  refine ⟨?_, ?_, h.1, h.2⟩
  · show (Matrix.of (Matrix.of.symm 1) : Mat k r) ∈ UWset k r Bs.z
    rw [Equiv.apply_symm_apply]; exact Formalism.FourierDecayAlt.P.C2x7.one_mem_UW Bs.z
  · show (Matrix.of (Matrix.of.symm 1) : Mat k r) ∈ Nset k r
    rw [Equiv.apply_symm_apply]; exact Formalism.QuantumDeterminants.WeylGroupFacts.mem_n_one
end Formalism.FourierDecayAlt.P.PBG
