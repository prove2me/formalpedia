-- Prove2me | Theorems.hex_42.hex_25.Thm_GlobalTheory_ColFockPf_step
-- name    : GlobalTheory.ColFockPf.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:08:30.424013+00:00
-- url     : https://prove2.me/theorems/42253ffc-bed9-5d92-8040-2f364cf2dd2d
-- title:
--   Col Fock Pf: step
-- statement:
--   The Col Fock Pf construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnRealDatumFockCombinationLargeDepth.lean#L124-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnRealDatumFockCombinationLargeDepth.lean#L124-L186

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDefinitePeriodChangeOfMeasures
import Definitions.hex_ed.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpAttChrMu
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvariant
import Definitions.hex_a2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerFockMovedReal
import Definitions.hex_5d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftReductionToFockVectorsUniform
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CentralEigenThetaIsFockVectorBoundedDegree
import Definitions.hex_dc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmZeroRat
import Definitions.hex_9c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealCentreActsByCharacterOnIsotypicSlices
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvari
import Definitions.hex_c2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContAutRapidDecBoundedIntegrable
import Definitions.hex_39.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealComponentCentralDefiniteUnitaryEqUnitScalar
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_e5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientSpaceEndomorphismScalarSchur
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnRealDatumFockCombinationLargeDepth
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_8e.hex_ae.Thm_Formalism_L2_Th1_F_ThreeTermRelation_step
import Theorems.hex_c9.hex_f6.Thm_Formalism_MainNotions_OrbitPlaces_KG_step
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_5a.hex_42.Thm_GlobalTheory_ChainEquiv_step
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_6d.hex_e5.Thm_GlobalTheory_UnitaryTransvection_step
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_7c.hex_d3.Thm_PI_UnitaryGroupMassFormula_LCG_DIdx_step
import Theorems.hex_f5.hex_c9.Thm_PI_UnitaryGroupMassFormula_QmMove_step
import Theorems.hex_18.hex_4d.Thm_PI_VolSemiDirect_W_Cj_step
import Theorems.hex_ef.hex_b3.Thm_PI_WAU_B_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ColFockPf
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}

theorem GlobalTheory.ColFockPf.step (hθ : IsInfFam θ) {A S A' : HSp D} {x : DefSp A} {y : DefSp S} {z : DefSp A'} (hx : x.Is) (hy : y.Is) (hz : z.Is)
    {k₀ : KerDat A S} {k₀' : KerDat S A'} (hk₀ : k₀.Is ψ θ x y) (hk₀' : k₀'.Is ψ θ y z) (χ : GA D A → ℂ)
    {C : WO A S → WO S A' → ℂ} (hC : IsBiVac ψ A S A' x.L y.L z.L C) (hs : IsBiSmooth C) :
    ∃ (n : ℕ) (P : Fin n → PolF D S.rank A.rank) (P' : Fin n → PolF D A'.rank S.rank) (χ' : GA D A' → ℂ),
      ∀ (vA : GlobalTheory.Unf.Vol A) (vS : GlobalTheory.Unf.Vol S) (k : KerDat A S) (k' : KerDat S A'), k.Is ψ θ x y → k'.Is ψ θ y z →
        k.vac = k₀.vac → k'.vac = k₀'.vac →
        (∀ a ∈ GinfC A, ∀ b ∈ GinfC S, ∀ f, IsThetaFunO ψ A S f → k.om (a, b) f = k₀.om (a, b) f) →
        (∀ a ∈ GinfC S, ∀ b ∈ GinfC A', ∀ f, IsThetaFunO ψ S A' f → k'.om (a, b) f = k₀'.om (a, b) f) →
        ∀ φ, GlobalTheory.Unf.IsContAut A φ → HasCen A χ φ →
          biLift k.om k'.om vA vS φ (biComb ψ A S A' k.c k'.c C) =
            ∑ i, k'.lift ψ θ (wv y vS) z (P' i) (k.lift ψ θ (wv x vA) (wv y vS) (P i) φ) ∧
          HasCen A' χ' (biLift k.om k'.om vA vS φ (biComb ψ A S A' k.c k'.c C)) := by sorry
