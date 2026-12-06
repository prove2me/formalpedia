-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.isTheta_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:14.473313+00:00
-- url     : https://prove2.me/submissions/ea44abde-6237-41f5-935c-3c1267b04db6

import Mathlib
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDirectionThetaNonzero
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Theorems.hex_be.hex_71.Thm_GlobalTheory_ThetaAllChar_isExpChar_of_isCharAF
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_ThetaAllChar_heisO_one_apply
import Theorems.hex_12.hex_36.Thm_GlobalTheory_ThetaAllChar_chi_add
import Theorems.hex_d6.hex_7f.Thm_GlobalTheory_ThetaAllChar_continuous_chi
import Theorems.hex_5a.hex_a5.Thm_GlobalTheory_ThetaAllChar_chi_rat
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_46.hex_2b.Thm_GlobalTheory_FinTranslate_continuous_symplOH
import Theorems.hex_d9.hex_26.Thm_GlobalTheory_FinTranslate_ker_mem_nhds
import Theorems.hex_28.hex_ab.Thm_GlobalTheory_FinTranslate_symplOH_add_left
import Theorems.hex_4e.hex_b5.Thm_GlobalTheory_FinTranslate_symplOH_neg_right
import Theorems.hex_04.hex_c1.Thm_GlobalTheory_FinTranslate_symplOH_skew
import Theorems.hex_92.hex_8a.Thm_GlobalTheory_FinTranslate_symplOH_zero_left
import Theorems.hex_92.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_symplOH_zero_left
import Theorems.hex_32.hex_36.Thm_GlobalTheory_OrientedHeis_continuous_symplOH
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_9f.hex_95.Thm_GlobalTheory_WeilVacMove_contDiff_additive
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_a7.hex_44.Thm_GlobalTheory_WeilVacMove_fst_symplOH
import Theorems.hex_55.hex_d8.Thm_GlobalTheory_WeilVacMove_snd_symplOH
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_WeilVacMove_symplOH_skew
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.ThetaAllChar
theorem _root_.solution (hψ : IsCharAF D.host.F ψ) {γ : WO S T} (h : γ ∈ ratL T S) : IsThetaFunO 1 S T (chi ψ S T γ) where
  quasi γ' w := by rw [chi_add, chi_rat hψ h (γ' := ratW T S γ') ⟨γ', rfl⟩, AddChar.one_apply]
  level := by
    haveI := (GlobalTheory.AdelicMatrixLattice.lattice D T S).1
    let K : AddSubgroup (WO S T) :=
      { carrier := {w | ψ (pairA D.host.F 0 (symplOH S T w γ).2) = 1}
        zero_mem' := by
          show ψ _ = 1
          rw [GlobalTheory.WeilVacMove.symplOH_zero_left]
          exact ψ.map_zero_eq_one
        add_mem' := fun {a b} ha hb => by
          have ha' : ψ _ = 1 := ha
          have hb' : ψ _ = 1 := hb
          show ψ _ = 1
          rw [← one_mul (1 : ℂ)]
          conv_rhs => rw [← ha']; arg 2; rw [ha', ← hb']
          rw [← AddChar.map_add_eq_mul, symplOH_add_left]
          congr 1
          exact Prod.ext (add_zero _).symm rfl
        neg_mem' := fun {a} ha => by
          have ha' : ψ _ = 1 := ha
          show ψ _ = 1
          have e : symplOH S T (-a) γ = -symplOH S T a γ := by
            rw [symplOH_skew, GlobalTheory.FinTranslate.symplOH_neg_right, neg_neg, symplOH_skew]
          have e2 : pairA D.host.F 0 (symplOH S T (-a) γ).2 = -pairA D.host.F 0 (symplOH S T a γ).2 := by
            rw [e]; exact Prod.ext neg_zero.symm rfl
          rw [e2, AddChar.map_neg_eq_inv, ha', inv_one] }
    have hK : IsOpen (K : Set (WO S T)) := by
      refine K.isOpen_of_mem_nhds (g := 0) ?_
      have h1 : Continuous fun w : WO S T => (symplOH S T w γ).2 :=
        continuous_snd.comp (GlobalTheory.FinTranslate.continuous_symplOH S T γ)
      exact h1.continuousAt.preimage_mem_nhds (x := 0) (t := {a | ψ (pairA D.host.F 0 a) = 1})
        (by rw [GlobalTheory.WeilVacMove.symplOH_zero_left]; exact GlobalTheory.FinTranslate.ker_mem_nhds hψ.1 hψ.2.1)
    refine ⟨K, hK, fun u hu h0 => ?_⟩
    funext w
    have h4 : symplOH S T u γ = pairA D.host.F 0 (symplOH S T u γ).2 :=
      Prod.ext (fst_symplOH S T u γ (Or.inl h0)) rfl
    have h5 : ψ (symplOH S T u γ) = 1 := by rw [h4]; exact hu
    rw [heisO_one_apply, chi_add, chi, chi, AddChar.map_add_eq_mul ψ (symplOH S T u γ), h5, mul_one, mul_one]
  cont := continuous_chi hψ.1 γ
  smooth k L hL h0 w := by
    obtain ⟨-, -, lam, hl, hlam⟩ := isExpChar_of_isCharAF hψ
    have e : (fun t => chi ψ S T γ (w + L t)) = fun t => chi ψ S T γ w *
        (Complex.exp (((phase lam S T γ).comp L) t) * Complex.exp (((phase lam S T γ).comp L) t)) := by
      funext t
      rw [chi_add]
      congr 1
      rw [chi, AddChar.map_add_eq_mul, hlam _ (snd_symplOH S T _ γ (Or.inl (h0 t)))]
      rfl
    have hs : ContDiff ℝ ∞ ((phase lam S T γ).comp L) :=
      contDiff_additive _ (hl.comp (continuous_symplOH S T hL continuous_const))
    rw [e]
    exact contDiff_const.mul (hs.cexp.mul hs.cexp)
end GlobalTheory.ThetaAllChar
