-- Prove2me | solution 1 for GlobalTheory.DualWeylTensor.sqAct_invTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:42:41.421269+00:00
-- url     : https://prove2.me/submissions/129d8436-2c1d-4c02-8d7d-18842bb05d52

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_21.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDimUnitaryKTypeEqDualWeylModule
import Definitions.hex_8a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorWeylModuleMapsInjectiveOnPureSpan
import Definitions.hex_37.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFockSSelf
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsBranchingMapEquivariantNonzeroCommon
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_13.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylKTypeTensorEqContragredientTranslatesSpan
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_cd.hex_21.Thm_GlobalTheory_RowLev_Red_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open GlobalTheory.ChiGrid GlobalTheory.RowReal GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DualWeylTensor
open MvPolynomial
namespace GlobalTheory.DualWeylTensor
theorem _root_.solution {n : ℕ} (lam : Formalism.BasicNotions.DomWeight n) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (f : MvPolynomial (Fin n × Fin n) ℂ) :
    Formalism.BasicNotions.sqAct ℂ n lam (Formalism.BasicNotions.inside₂ ℂ n (GlobalTheory.Branching.unitaryIncl n u)) f =
      ((u : Matrix (Fin n) (Fin n) ℂ).det ^ (-lam.detShift)) • Formalism.GradedWeylDivisibility.rowAct ℂ (u : Matrix (Fin n) (Fin n) ℂ)ᴴ f := by
  have hm : ((Formalism.BasicNotions.inside₂ ℂ n (GlobalTheory.Branching.unitaryIncl n u) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      ((u : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᵀ := by
    show (((GlobalTheory.Branching.unitaryIncl n u)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ = _
    rw [← map_inv, GlobalTheory.Branching.unitaryIncl_coe]
    rfl
  have hu : (u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 u.2
    rwa [Matrix.star_eq_conjTranspose] at this
  have hd : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = ((u : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ := by
    have h1 : (u : Matrix (Fin n) (Fin n) ℂ).det * (u : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
      rw [← Matrix.det_mul, hu, Matrix.det_one]
    exact (eq_inv_of_mul_eq_one_right h1)
  unfold Formalism.BasicNotions.sqAct Formalism.BasicNotions.detPow
  rw [hm, Matrix.transpose_transpose, Units.val_zpow_eq_zpow_val, Matrix.GeneralLinearGroup.val_det_apply, hm,
    Matrix.det_transpose, hd, inv_zpow', zpow_neg]
end GlobalTheory.DualWeylTensor
