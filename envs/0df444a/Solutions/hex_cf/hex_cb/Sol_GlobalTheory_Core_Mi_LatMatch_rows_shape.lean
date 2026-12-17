-- Prove2me | solution 1 for GlobalTheory.Core.Mi.LatMatch.rows_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:15:42.057749+00:00
-- url     : https://prove2.me/submissions/7e2c92d6-ad04-4857-83c6-67759775eb86

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_05.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatNotSelfDual
import Definitions.hex_b3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstanceIotaReadoutRealTrivialStabilizerUnitary
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselColumnFormCentralTranslation
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanSingletonMulIdealCompletionIff
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionLocallyPrincipal
import Definitions.hex_3d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoprimeScalingIdealValuationLe
import Definitions.hex_a2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeRationalLineTraceFractionalIdealStatement
import Definitions.hex_77.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowLatticeSelfDualComponentsRescaledWordFrameStatement
import Definitions.hex_59.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLineStableLatticeSplitsAlongWittSelfDualStatement
import Definitions.hex_83.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLevelLineVectorPrimitiveRowLatticeNormStatement
import Definitions.hex_97.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowLineIdealEqInverseDifferentPowStatement
import Definitions.hex_d7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransportCorrectionCarriesColumnLatticeRowTraceStatement
import Definitions.hex_f7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiPrimitiveOfInverseDifferentLinesStatement
import Definitions.hex_66.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomotheticOfMonomialPrimitiveSelfDualCoresStatement
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceComponentMonomialLatticeSplitCoreStatement
import Definitions.hex_a6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlaceStatement
import Definitions.hex_df.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeSplitsOffUnitNormLineAtPlaceStatement
import Definitions.hex_3a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticesSameSplitShapeCarriedByCentralStatement
import Definitions.hex_9d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastWittLineOfBesselJacobiLatticesGoodStatement
import Definitions.hex_e6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilShapeOfFrameMovesStatement
import Definitions.hex_cf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemChainLevelIffCarriesLatticeOffLevelStatement
import Definitions.hex_2c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCentralElementHomotheticGluedCoresStatement
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColumnLevelIffRowLatticeKeptAtPlaceStatement
import Definitions.hex_e8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingStabilisesIffCoreStabilisesStatement
import Definitions.hex_31.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthogonalSumCoresHomotheticOffLevelStatement
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCentralGlueLocalHomothetiesStatement
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFrameFinitePartMulOfCarriesLatticeStatement
import Definitions.hex_4f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabMatch
import Theorems.hex_36.hex_44.Thm_GlobalTheory_Core_Mi_LatMatch_line_loc
import Theorems.hex_7e.hex_ec.Thm_GlobalTheory_Core_Mi_LatMatch_col_e_ne
import Theorems.hex_d2.hex_03.Thm_P2M_GlobalTheory_Core_Mi_LatMatch_col_e__ne_477454d21922
import Theorems.hex_9f.hex_d9.Thm_GlobalTheory_Core_Mi_LatMatch_scl_ne
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_43.hex_a9.Thm_GlobalTheory_T_besselLevelLineVector_primitive_rowLattice_norm
import Theorems.hex_f1.hex_68.Thm_GlobalTheory_T_rowLattice_selfDual_components_rescaled_word_frame
import Theorems.hex_98.hex_25.Thm_GlobalTheory_T_rowLineIdeal_eq_inverseDifferent_pow
import Theorems.hex_d0.hex_95.Thm_GlobalTheory_T_selfDual_lineStable_lattice_splitsAlongWitt_selfDualCore
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.LatMatch
variable {D : D7}
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D} {u : D.what₂.Word}
  {ψ : AddChar (AF D.host.F) ℂ} {B : SBes X h u ψ (D.sp.X 0)} {μ lam : D.host.E}
namespace GlobalTheory.Core.Mi.LatMatch
theorem _root_.solution (hE : GlobalTheory.Core.Mi.IdE X) (hF : B.FrameAt μ lam) :
    IsSelfDualC (D.sp.Y 0) (latS D) ∧ IsSelfDualC B.V₀ (coreLat B.d (latS D)) ∧
    (∀ v, MonoAt B.d (latS D) (coreLat B.d (latS D)) v) ∧
    (∀ v (i : Fin D.R.rS), ∀ a ∈ idAt D (· = v), colMul B.d.jX i a ∈ latV (D.sp.Y 0) (latS D) (· = v) ↔
      incA D (GlobalTheory.Core.SBesEx.scl μ lam i) * a ∈ idV (dI D ^ (D.R.rS - i.1)) v) ∧
    (∀ v (i : Fin D.R.rS), ∀ a ∈ idAt D (· = v), colMul B.d.jY i a ∈ latV (D.sp.Y 0) (latS D) (· = v) ↔
      incA D (star (GlobalTheory.Core.SBesEx.scl μ lam i))⁻¹ * a ∈ idV (dI D ^ (D.R.rS - i.1))⁻¹ v) ∧
    ∀ v, LineAt (vecB B.o B.ζ) μ (coreLat B.d (latS D)) v := by
  obtain ⟨h1, h2, h3, h4⟩ := GlobalTheory.T.rowLattice_selfDual_components_rescaled_word_frame D X h u ψ _ B μ lam hE hF
  obtain ⟨h5, h6⟩ := GlobalTheory.T.selfDual_lineStable_lattice_splitsAlongWitt_selfDualCore D _ _ _ B.d (latS D) h1 h2
  obtain ⟨h7, -, h8⟩ := GlobalTheory.T.besselLevelLineVector_primitive_rowLattice_norm D X h u ψ _ B μ lam hE hF
  refine ⟨h1, h5, h6, fun v i => ?_, fun v i => ?_, fun v a ha => ?_⟩
  · rw [← GlobalTheory.T.rowLineIdeal_eq_inverseDifferent_pow D i]
    exact line_loc h1 (col_e_ne B.d i) (scl_ne hF i) (h3 i) v
  · rw [← GlobalTheory.T.rowLineIdeal_eq_inverseDifferent_pow D i]
    exact line_loc h1 (col_e'_ne B.d i) (inv_ne_zero (star_ne_zero.2 (scl_ne hF i))) (h4 i) v
  · rw [line_loc h5 h8 hF.ne h7 v a ha, GlobalTheory.SeeSaw.idV_one_eq_intAt]
end GlobalTheory.Core.Mi.LatMatch
