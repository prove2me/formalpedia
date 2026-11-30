-- Prove2me | solution 1 for Formalism.MainNotions.J.nprimeMu_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:00.260668+00:00
-- url     : https://prove2.me/submissions/b931f2ca-09ab-44c7-9c80-229566b88e78

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_ae.hex_84.Thm_Formalism_MainNotions_J_sum_lwP_le_primes
import Theorems.hex_57.hex_64.Thm_Formalism_MainNotions_J_sum_log_union_le
import Theorems.hex_6f.hex_4d.Thm_Formalism_MainNotions_J_sum_log_primes_le
import Theorems.hex_87.hex_c6.Thm_Formalism_MainNotions_J_sum_log_primeFactors_le
import Theorems.hex_6a.hex_06.Thm_Formalism_MainNotions_J_round_le
import Theorems.hex_c8.hex_9b.Thm_Formalism_MainNotions_J_sg_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (L : SizeData₂ D) (hdef : DV.NprimeDef D L) (hZ : L.ZeroAbove)
    (hXpp : 0 ≤ L.sc.X'' D.R.n) (u : D.what₂.Word)
    (hX : ∀ v, IsUnit ((D.div.Nu u).X v).det)
    (hfg : (D.div.Nu u).L.FG) (hne : (D.div.Nu u).L ≠ ⊥) :
    |(D.div.Nu u).mu - (L.NuH u).mu - ∑ w ∈ L.supp, SizeData₂.sz w (L.sg u w)| ≤
      2 * (L.sc.X'' D.R.n * Real.log 4 + (Real.log ((D.mem u).A.T : ℝ) + (Real.log (D.host.g 0 : ℝ) +
        (Real.log (D.host.g 1 : ℝ) + (Real.log (D.host.d : ℝ) +
          Real.log ((D.mem u).C.DGam : ℝ)))))) := by
  classical
  refine (round_le D L hdef u hX hfg hne).trans ?_
  set N : ℕ := ⌊L.sc.X'' D.R.n⌋₊ with hN
  set P : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime ∪ ({(D.mem u).A.T} ∪ ({D.host.g 0} ∪
    ({D.host.g 1} ∪ ({D.host.d} ∪ (D.mem u).C.DGam.primeFactors)))) with hP
  have hmem : ∀ w ∈ L.supp.filter (fun w => L.sg u w ≠ 0), D.what₂.places.resChar w ∈ P := by
    intro w hw
    have hsg := (Finset.mem_filter.1 hw).2
    by_contra hcon
    simp only [hP, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      not_or, not_and] at hcon
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcon
    apply hsg
    refine sg_eq_zero D L hZ u w ?_ c2 ?_ c5 ?_
    · have : ¬ D.what₂.places.resChar w < N + 1 := fun h => c1 h (D.what₂.places.resChar_prime w)
      have h' : N < D.what₂.places.resChar w := by omega
      exact Nat.lt_of_floor_lt h'
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨c3, c4⟩
    · intro hd
      exact c6 (Nat.mem_primeFactors.2 ⟨D.what₂.places.resChar_prime w, hd, (D.mem u).C.DGam_pos.ne'⟩)
  have h1 := sum_lwP_le_primes D _ P hmem
  have hNle : (N : ℝ) ≤ L.sc.X'' D.R.n := Nat.floor_le hXpp
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : ∑ p ∈ P, Real.log (p : ℝ) ≤ L.sc.X'' D.R.n * Real.log 4 +
      (Real.log ((D.mem u).A.T : ℝ) + (Real.log (D.host.g 0 : ℝ) +
        (Real.log (D.host.g 1 : ℝ) + (Real.log (D.host.d : ℝ) +
          Real.log ((D.mem u).C.DGam : ℝ))))) := by
    rw [hP]
    refine (sum_log_union_le _ _).trans (add_le_add ((sum_log_primes_le N).trans
      (mul_le_mul_of_nonneg_right hNle hlog4)) ?_)
    refine (sum_log_union_le _ _).trans (add_le_add (by rw [Finset.sum_singleton]) ?_)
    refine (sum_log_union_le _ _).trans (add_le_add (by rw [Finset.sum_singleton]) ?_)
    refine (sum_log_union_le _ _).trans (add_le_add (by rw [Finset.sum_singleton]) ?_)
    refine (sum_log_union_le _ _).trans (add_le_add (by rw [Finset.sum_singleton]) ?_)
    exact sum_log_primeFactors_le _ (D.mem u).C.DGam_pos
  linarith
end Formalism.MainNotions.J
