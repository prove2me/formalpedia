-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL.iso_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:12.709517+00:00
-- url     : https://prove2.me/submissions/82508a30-a087-484c-a5ac-5fff40a2ec77

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_81.hex_c2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopIso
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_9f.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopNorm
import Theorems.hex_11.hex_de.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_avg_sub
import Theorems.hex_b8.hex_64.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_crD_U
import Theorems.hex_7a.hex_b1.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_crD_smul
import Theorems.hex_f0.hex_97.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_al_mul_conj
import Theorems.hex_f5.hex_83.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_crD_shift
import Theorems.hex_da.hex_14.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_ep_mul_conj
import Theorems.hex_bd.hex_51.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_ep_eq_one_iff
import Theorems.hex_ba.hex_47.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_int_zero_of_char
import Theorems.hex_45.hex_b2.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_intOn_of_full
import Theorems.hex_02.hex_f3.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_countable_of_full
import Theorems.hex_8c.hex_ea.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_fd_of_full
import Theorems.hex_72.hex_49.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_full_inf
import Theorems.hex_ae.hex_cf.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_U_cont
import Theorems.hex_12.hex_f7.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_dens_cont
import Theorems.hex_a7.hex_af.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_crD_cont
import Theorems.hex_02.hex_2c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_crD_self
import Theorems.hex_92.hex_78.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_normSq_eq
import Theorems.hex_26.hex_ea.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_crD_Mper
import Theorems.hex_21.hex_4e.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_trm_cont
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_0b.hex_43.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IO_Iop_mem_ThSp
import Theorems.hex_e7.hex_be.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_dens_periodic
import Theorems.hex_54.hex_cf.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_normSq_U_of_full
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions MeasureTheory
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
open scoped Pointwise ENNReal Function
variable {D : Car} {N N' : ℕ}
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions MeasureTheory Formalism.L2.Ker.Cd.IntegralLatticeDensity.IO
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
open scoped Pointwise ENNReal Function
variable {D : Car} {N N' : ℕ}
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions MeasureTheory Formalism.L2.Ker.Cd.IntegralLatticeDensity.IO
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
open scoped Pointwise ENNReal Function
variable {D : Car} {N N' : ℕ}
private theorem crD_const_mul_sum (T : Tor D) (c : ℂ) {ι : Type*} (s : Finset ι) (A : ι → VC D N N' → ℂ)
    (z : VC D N N') :
    crD T (fun w => c * ∑ i ∈ s, A i w) (fun w => c * ∑ i ∈ s, A i w) z =
      c * starRingEnd ℂ c * ∑ i ∈ s, ∑ j ∈ s, crD T (A i) (A j) z := by
  simp only [crD]
  rw [map_mul, map_sum]
  calc c * (∑ i ∈ s, A i z) * (starRingEnd ℂ c * ∑ j ∈ s, starRingEnd ℂ (A j z)) *
        ((Real.exp (-Real.pi * (Hf D T z z).re) : ℝ) : ℂ)
      = c * starRingEnd ℂ c * ((∑ i ∈ s, A i z) * (∑ j ∈ s, starRingEnd ℂ (A j z)) *
        ((Real.exp (-Real.pi * (Hf D T z z).re) : ℝ) : ℂ)) := by ring
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions MeasureTheory Formalism.L2.Ker.Cd.IntegralLatticeDensity.IO
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
end Formalism.L2.Ker.Cd.IntegralLatticeDensity
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions MeasureTheory Formalism.L2.Ker.Cd.IntegralLatticeDensity.IO
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
open scoped Pointwise ENNReal Function
variable {D : Car} {N N' : ℕ}
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
theorem _root_.solution (T : Tor D) {La₁ La₂ : AddSubgroup (VC D N N')}
    (h₁ : FullLat La₁) (h₂ : FullLat La₂)
    [Finite (La₂ ⧸ La₁.addSubgroupOf La₂)] [Finite (La₁ ⧸ La₂.addSubgroupOf La₁)]
    (hZ : ∀ x ∈ La₂, ∀ y ∈ La₂, ∃ b : ℤ, (Hf D T x y).im = b)
    (hS : SemiChar T La₂)
    (hSD : ∀ v ∈ La₂, (∀ y ∈ La₁, ∃ b : ℤ, (Hf D T v y).im = b) → v ∈ La₁)
    {G : VC D N N' → ℂ} (hG : G ∈ ThSp D T La₁) :
    normSq D T La₂ (Iop D T La₁ La₂ G) = normSq D T La₁ G := by
  have hGc : Continuous G := hG.1.continuous
  have hI := Iop_mem_ThSp T hS hG
  have hM : FullLat (La₁ ⊓ La₂) := full_inf h₁ h₂
  haveI : Countable (La₁ ⊓ La₂ : AddSubgroup (VC D N N')) := countable_of_full hM
  haveI : Countable La₁ := countable_of_full h₁
  haveI : Countable La₂ := countable_of_full h₂
  obtain ⟨t, ht⟩ := fd_of_full hM
  haveI : Finite (La₂ ⧸ (La₁ ⊓ La₂).addSubgroupOf La₂) := by
    rw [AddSubgroup.inf_addSubgroupOf_right]
    infer_instance
  haveI : Finite (La₁ ⧸ (La₁ ⊓ La₂).addSubgroupOf La₁) := by
    rw [AddSubgroup.inf_addSubgroupOf_left]
    infer_instance
  haveI := Fintype.ofFinite (La₂ ⧸ La₁.addSubgroupOf La₂)
  have hs₁ := Classical.epsilon_spec (fd_of_full h₁)
  have hs₂ := Classical.epsilon_spec (fd_of_full h₂)
  have hd0 : ∀ (F : VC D N N' → ℂ) z, 0 ≤ Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T F z := fun F z => by
    unfold Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens
    positivity

  have e1 : normSq D T La₂ (Iop D T La₁ La₂ G) = ⨍ z in t, Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T (Iop D T La₁ La₂ G) z := by
    rw [normSq_eq]
    exact (avg_sub inf_le_right hs₂ ht _ (hd0 _) (dens_cont T hI.1.continuous)
      (fun g hg z => dens_periodic T La₂ _ hI g hg z)).symm
  have hdU : ∀ x w, Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T (U D T x G) w = Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T G (w + x) := fun x w => by
    have h := crD_U T G G x w
    rw [crD_self, crD_self] at h
    exact_mod_cast h

  have hUx : ∀ x : VC D N N', ⨍ z in t, Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T (U D T x G) z = normSq D T La₁ G := by
    intro x
    rw [← normSq_U_of_full T La₁ h₁ G hG x, normSq_eq]
    refine avg_sub inf_le_left hs₁ ht _ (hd0 _) (dens_cont T (U_cont T hGc x)) ?_
    intro g hg z
    rw [hdU, hdU, show z + g + x = z + x + g by abel, dens_periodic T La₁ G hG g hg]
  have hn0 : (((La₁.addSubgroupOf La₂).index : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr AddSubgroup.index_ne_zero_of_finite
  have hcard : Fintype.card (La₂ ⧸ La₁.addSubgroupOf La₂) = (La₁.addSubgroupOf La₂).index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hxq : ∀ q : La₂ ⧸ La₁.addSubgroupOf La₂, ((Quotient.out q : La₂) : VC D N N') ∈ La₂ := fun q => (Quotient.out q).2
  have hint : ∀ q q' : La₂ ⧸ La₁.addSubgroupOf La₂,
      MeasureTheory.IntegrableOn (crD T (trm T G ((Quotient.out q : La₂) : VC D N N')) (trm T G ((Quotient.out q' : La₂) : VC D N N'))) t volume :=
    fun q q' => intOn_of_full hM ht _ (crD_cont T (trm_cont T hGc _) (trm_cont T hGc _))
      (crD_Mper T hG hZ (hxq q) (hxq q'))

  have hoff : ∀ q q' : La₂ ⧸ La₁.addSubgroupOf La₂, q ≠ q' →
      ∫ z in t, crD T (trm T G ((Quotient.out q : La₂) : VC D N N')) (trm T G ((Quotient.out q' : La₂) : VC D N N')) z = 0 := by
    intro q q' hqq'
    have hnot : ((Quotient.out q : La₂) : VC D N N') - ((Quotient.out q' : La₂) : VC D N N') ∉ La₁ := by
      intro hmem
      apply hqq'
      have e1 : (QuotientAddGroup.mk (Quotient.out q) : La₂ ⧸ La₁.addSubgroupOf La₂) = q := Quotient.out_eq q
      have e2 : (QuotientAddGroup.mk (Quotient.out q') : La₂ ⧸ La₁.addSubgroupOf La₂) = q' :=
        Quotient.out_eq q'
      rw [← e1, ← e2, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
        AddSubgroup.coe_neg]
      have h3 : -((Quotient.out q : La₂) : VC D N N') + ((Quotient.out q' : La₂) : VC D N N') = -(((Quotient.out q : La₂) : VC D N N') - ((Quotient.out q' : La₂) : VC D N N')) := by abel
      rw [h3]
      exact La₁.neg_mem hmem
    have hex : ∃ y ∈ La₁, ¬ ∃ b : ℤ, (Hf D T (((Quotient.out q : La₂) : VC D N N') - ((Quotient.out q' : La₂) : VC D N N')) y).im = b := by
      by_contra hcon
      push_neg at hcon
      exact hnot (hSD _ (La₂.sub_mem (hxq q) (hxq q')) hcon)
    obtain ⟨y, hy, hyb⟩ := hex
    refine int_zero_of_char ht _ (crD_Mper T hG hZ (hxq q) (hxq q')) y
      (ep T ((Quotient.out q : La₂) : VC D N N') y * starRingEnd ℂ (ep T ((Quotient.out q' : La₂) : VC D N N') y)) ?_ (fun z => crD_shift T hG hy _ _ z)
    rw [ep_mul_conj]
    exact fun h1 => hyb ((ep_eq_one_iff _).1 h1)

  have hdiag : ∀ (q : La₂ ⧸ La₁.addSubgroupOf La₂) z, crD T (trm T G ((Quotient.out q : La₂) : VC D N N')) (trm T G ((Quotient.out q : La₂) : VC D N N')) z =
      ((Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T (U D T ((Quotient.out q : La₂) : VC D N N') G) z : ℝ) : ℂ) := by
    intro q z
    show crD T (fun w => al D T ((Quotient.out q : La₂) : VC D N N') * U D T ((Quotient.out q : La₂) : VC D N N') G w)
      (fun w => al D T ((Quotient.out q : La₂) : VC D N N') * U D T ((Quotient.out q : La₂) : VC D N N') G w) z = _
    rw [crD_smul, al_mul_conj, one_mul, crD_self]

  have hexp : ∀ z, ((Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T (Iop D T La₁ La₂ G) z : ℝ) : ℂ) =
      ((((La₁.addSubgroupOf La₂).index : ℝ))⁻¹ : ℂ) * ∑ q : La₂ ⧸ La₁.addSubgroupOf La₂, ∑ q' : La₂ ⧸ La₁.addSubgroupOf La₂,
        crD T (trm T G ((Quotient.out q : La₂) : VC D N N')) (trm T G ((Quotient.out q' : La₂) : VC D N N')) z := by
    intro z
    rw [← crD_self]
    have hI' : Iop D T La₁ La₂ G = fun w => ((Real.sqrt ((La₁.addSubgroupOf La₂).index : ℝ))⁻¹ : ℂ) *
        ∑ q : La₂ ⧸ La₁.addSubgroupOf La₂, trm T G ((Quotient.out q : La₂) : VC D N N') w := by
      funext w
      unfold Formalism.L2.Ker.Cd.TaylorLogMetric.Iop
      rw [finsum_eq_sum_of_fintype]
      rfl
    have hcc : ((Real.sqrt ((La₁.addSubgroupOf La₂).index : ℝ))⁻¹ : ℂ) * starRingEnd ℂ ((Real.sqrt ((La₁.addSubgroupOf La₂).index : ℝ))⁻¹ : ℂ) =
        ((((La₁.addSubgroupOf La₂).index : ℝ))⁻¹ : ℂ) := by
      rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [hI', crD_const_mul_sum, hcc]
  have hint_sum : ∫ z in t, ((Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T (Iop D T La₁ La₂ G) z : ℝ) : ℂ) =
      ((((La₁.addSubgroupOf La₂).index : ℝ))⁻¹ : ℂ) * ∑ q : La₂ ⧸ La₁.addSubgroupOf La₂,
        ((∫ z in t, Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T (U D T ((Quotient.out q : La₂) : VC D N N') G) z : ℝ) : ℂ) := by
    simp_rw [hexp]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum _
      (fun q _ => MeasureTheory.integrable_finset_sum _ (fun q' _ => hint q q'))]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MeasureTheory.integral_finset_sum _ (fun q' _ => hint q q'),
      Finset.sum_eq_single q (fun q' _ hq' => hoff q q' (Ne.symm hq'))
        (fun h => absurd (Finset.mem_univ q) h)]
    simp_rw [hdiag]
    exact integral_ofReal
  have hreal : ∫ z in t, Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T (Iop D T La₁ La₂ G) z =
      (((La₁.addSubgroupOf La₂).index : ℝ))⁻¹ * ∑ q : La₂ ⧸ La₁.addSubgroupOf La₂, ∫ z in t, Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T (U D T ((Quotient.out q : La₂) : VC D N N') G) z := by
    have h := hint_sum
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have hU' : ∀ q : La₂ ⧸ La₁.addSubgroupOf La₂,
      (volume t).toReal⁻¹ * ∫ z in t, Formalism.L2.Ker.Cd.IntegralLatticeDensity.dens D T (U D T ((Quotient.out q : La₂) : VC D N N') G) z = normSq D T La₁ G := by
    intro q
    rw [← hUx ((Quotient.out q : La₂) : VC D N N'), MeasureTheory.setAverage_eq, MeasureTheory.measureReal_def,
      smul_eq_mul]
  rw [e1, MeasureTheory.setAverage_eq, MeasureTheory.measureReal_def, smul_eq_mul, hreal, mul_left_comm, Finset.mul_sum]
  simp_rw [hU']
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
