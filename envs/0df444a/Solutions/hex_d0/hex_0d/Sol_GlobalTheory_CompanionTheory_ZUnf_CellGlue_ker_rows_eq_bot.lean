-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZUnf.CellGlue.ker_rows_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:04:52.771545+00:00
-- url     : https://prove2.me/submissions/e18bc719-15d0-4296-8800-89f84047dc4d

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_66.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingHolds
import Definitions.hex_71.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainFourierUnfolding
import Definitions.hex_74.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellCosetsHermitianParam
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCellInvariantUnipotent
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Definitions.hex_04.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinConvergent
import Definitions.hex_9e.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowD
import Definitions.hex_3c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelParabolicQuotientIffRowsStatement
import Definitions.hex_d5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCellBlockNormalFormStatement
import Definitions.hex_f7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBlockInvertibleCriterionStatement
import Definitions.hex_86.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicFactorizationRowsStatement
import Definitions.hex_1f.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowsProportionalOfTransformStatement
import Definitions.hex_de.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowsOfWeylHeisenbergProductStatement
import Definitions.hex_2d.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylHeisenbergLeviRationalStatement
import Definitions.hex_43.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeisenbergCentreRationalFormStatement
import Definitions.hex_75.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeisenbergCosetsParamRational
import Theorems.hex_bd.hex_93.Thm_GlobalTheory_CompanionTheory_ZUnf_CellGlue_bl_mulVec_zinc
import Theorems.hex_58.hex_3f.Thm_GlobalTheory_CompanionTheory_ZUnf_CellGlue_zinc_eq_zero
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.Eis GlobalTheory.CompanionTheory.SwUnf
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect GlobalTheory.CompanionTheory.Hypotheses₂.WeilU
open PositivityTheory.Rg.Rsw
open GlobalTheory.CompanionTheory.ZUnf GlobalTheory.Eis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZUnf GlobalTheory.CompanionTheory.ZUnf.CellGlue
variable {K : Type} [Field K] {n ρ p : ℕ}
namespace GlobalTheory.CompanionTheory.ZUnf.CellGlue
theorem _root_.solution (hn : ρ + p = n) {T : Matrix (Fin n) (Fin n) K} (hT : IsUnit T.det)
    (η : Matrix (Fin ρ) (Fin p) K) (a c : Matrix (Fin p) (Fin p) K) :
    LinearMap.ker ((T * rowC hn η a c).mulVecLin ∘ₗ zinc hn) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have h0 : (T * rowC hn η a c).mulVec (zinc hn v) = 0 := hv
  rw [← Matrix.mulVec_mulVec] at h0
  have h1 : (rowC hn η a c).mulVec (zinc hn v) = 0 := by
    have := congrArg (T⁻¹).mulVec h0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hT, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  have h2 : (rowC hn η a c).mulVec (zinc hn v) = - zinc hn v := bl_mulVec_zinc hn _ _ _
  rw [h2, neg_eq_zero] at h1
  exact zinc_eq_zero hn h1
end GlobalTheory.CompanionTheory.ZUnf.CellGlue
