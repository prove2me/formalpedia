-- Prove2me | solution 1 for GlobalTheory.Unf.DoubleSum.val_incX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:03:50.154512+00:00
-- url     : https://prove2.me/submissions/e811bd33-73b6-4cb1-8ab9-118c45dd0615

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_d8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateDecayRealEntriesStatement
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TsumAdelicMatrixSchwartzMajorantRationalNeTopStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModelStatement
import Definitions.hex_c9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctionsStatement
import Definitions.hex_64.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoundedFunctionalThetaEstimateStatement
import Definitions.hex_2e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterAnnihilatorCompactBoxStatement
import Definitions.hex_f2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleSumWeightedBoundStatement
import Definitions.hex_6b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaDoubleAbsoluteSumSobolevBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_68.hex_02.Thm_GlobalTheory_MixModel_HypDec_symplO_incX_incAdj
import Theorems.hex_e6.hex_1a.Thm_GlobalTheory_OrientedHeis_symplO_skew
import Theorems.hex_60.hex_d2.Thm_GlobalTheory_PlaceModel_symplO_skew
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_d3.hex_05.Thm_GlobalTheory_T_heisenbergOperator_thetaFunctional_mixedSourceModel
import Theorems.hex_34.hex_82.Thm_GlobalTheory_T_heisenbergThetaMixedModelTarget_of_mixedModel
import Theorems.hex_0a.hex_67.Thm_GlobalTheory_T_mixedCoordinates_of_thetaFunction_are_thetaFunctions
import Theorems.hex_a3.hex_3e.Thm_GlobalTheory_WeilVacMove_symplO_skew
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.DoubleSum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {S S₀ T T₀ : HSp D} {ρ σ : ℕ} (d : HypDec S S₀ ρ) (d' : HypDec T T₀ σ) (v : VolM D T.rank ρ)
  (v' : VolM D σ S₀.rank)
namespace GlobalTheory.Unf.DoubleSum
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (x : Mx D T.rank ρ) (y : Mx D S₀.rank σ) (ξ : Mx D σ S₀.rank)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    val ψ d d' v v' x y (heisO ψ S T (d.ext0 T (d'.incX S₀ ξ)) f) =
      ψ (-(Algebra.trace (AF D.host.F) (AE D) (y ⬝ ξ).trace)) * val ψ d d' v v' x y f := by
  rw [val, (GlobalTheory.T.heisenbergOperator_thetaFunctional_mixedSourceModel D ψ hψ S S₀ T ρ d v f hf).2.2.1,
    (GlobalTheory.T.heisenbergThetaMixedModelTarget_of_mixedModel D ψ hψ S₀ T T₀ σ d' v'.μ v'.𝓕 v'.covol _
      ((GlobalTheory.T.mixedCoordinates_of_thetaFunction_are_thetaFunctions D ψ hψ).1 S S₀ T ρ d v.μ v.𝓕 v.covol f hf x)).1,
    GlobalTheory.OrientedHeis.symplO_skew, d'.symplO_incX_incAdj]
  rfl
end GlobalTheory.Unf.DoubleSum
