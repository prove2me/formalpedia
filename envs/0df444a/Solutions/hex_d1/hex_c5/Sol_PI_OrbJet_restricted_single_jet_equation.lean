-- Prove2me | solution 1 for PI.OrbJet.restricted_single_jet_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:39:58.419687+00:00
-- url     : https://prove2.me/submissions/c7b1a8f2-e9d4-4da5-93c5-a994296951ad

import Definitions.hex_af.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_Lemmas
import Definitions.hex_5a.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_RestrictedSingleJetEquation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d7.hex_86.Thm_PI_OrbJet_constantCoeff_jetLogG
import Theorems.hex_3b.hex_84.Thm_PI_OrbJet_constantCoeff_logPl
import Theorems.hex_6c.hex_2f.Thm_PI_OrbJet_killCompl_X_one
import Theorems.hex_82.hex_80.Thm_PI_OrbJet_killCompl_expS
import Theorems.hex_a6.hex_ff.Thm_PI_OrbJet_killCompl_logPl
import Theorems.hex_ab.hex_59.Thm_PI_OrbJet_restr1_eq_killCompl
import Theorems.hex_c8.hex_90.Thm_PI_OrbJet_subst_killCompl_X_one
import Theorems.hex_f1.hex_ea.Thm_PI_OrbShared_hasSubst_killCompl
import Theorems.hex_ef.hex_ea.Thm_PI_OrbShared_killCompl_eq_subst
import Theorems.hex_03.hex_03.Thm_PI_OrbShared_killCompl_subst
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
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open MvPowerSeries PI.OrbShared
variable {D : D7}
namespace PI.OrbJet
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hn : nP D p = 1) {N0 N1 : ℕ} (z : Pl D)
    (Th U : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) (ep0 : ℂ_[p])
    (be : Pl D → MvPowerSeries (ZMod 2) ℂ_[p]) (hbe : ∀ z, constantCoeff (be z) = 0)
    (ep sg : Pl D → ℂ_[p])
    (hEq : subst (fun v : Pl D × Fin N0 × Fin N1 => C ep0 * logPl D p v) Th =
        U * subst (logPl D p (β := Fin N0 × Fin N1))
          (OJ.expS ℂ_[p] (∑ z : Pl D, (sg z / 2) • ∑ a : Fin N0, ∑ b : Fin N1,
            subst (fun s : ZMod 2 => if s = 0 then
                (X (z, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])
              else C (ep z) * X (z, a, b)) (be z)))) :
    subst (fun v : ZMod 1 × Fin N0 × Fin N1 => C ep0 * jetLogG p 1 v) (restr1 D p z Th) =
      killCompl (embOne z N0 N1) U * subst (jetLogG p 1 (β := Fin N0 × Fin N1))
        (OJ.expS ℂ_[p] ((sg z / 2) • ∑ a : Fin N0, ∑ b : Fin N1,
          subst (fun s : ZMod 2 => if s = 0 then
              (X ((0 : ZMod 1), a, b) : MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[p])
            else C (ep z) * X ((0 : ZMod 1), a, b)) (be z))) := by
  set e := embOne z N0 N1 with he
  have hA : HasSubst (fun v : Pl D × Fin N0 × Fin N1 => (C ep0 * logPl D p v : MvPowerSeries _ ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero (fun v => by simp [constantCoeff_logPl])
  have hL : HasSubst (logPl D p (β := Fin N0 × Fin N1)) :=
    hasSubst_of_constantCoeff_zero (fun v => constantCoeff_logPl p v)
  have hJ : HasSubst (jetLogG p 1 (β := Fin N0 × Fin N1)) :=
    hasSubst_of_constantCoeff_zero (fun v => constantCoeff_jetLogG p 1 v)
  have hB : HasSubst (fun v : ZMod 1 × Fin N0 × Fin N1 => (C ep0 * jetLogG p 1 v : MvPowerSeries _ ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero (fun v => by simp [constantCoeff_jetLogG])
  have hρ : HasSubst (fun v : Pl D × Fin N0 × Fin N1 => killCompl e (X v : MvPowerSeries _ ℂ_[p])) :=
    hasSubst_killCompl e HasSubst.X
  have hσ0 : ∀ (y : Pl D) (a : Fin N0) (b : Fin N1) (s : ZMod 2),
      constantCoeff (if s = 0 then (X (y, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])
        else C (ep y) * X (y, a, b)) = 0 := by
    intro y a b s; split_ifs <;> simp
  have hσ : ∀ (y : Pl D) (a : Fin N0) (b : Fin N1), HasSubst (fun s : ZMod 2 =>
      if s = 0 then (X (y, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])
        else C (ep y) * X (y, a, b)) :=
    fun y a b => hasSubst_of_constantCoeff_zero (hσ0 y a b)
  set S : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p] := ∑ z : Pl D, (sg z / 2) • ∑ a : Fin N0, ∑ b : Fin N1,
      subst (fun s : ZMod 2 => if s = 0 then
          (X (z, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])
        else C (ep z) * X (z, a, b)) (be z) with hSdef
  have hS : constantCoeff S = 0 := by
    rw [hSdef, map_sum]
    apply Finset.sum_eq_zero
    intro y _
    rw [← coeff_zero_eq_constantCoeff_apply, map_smul, map_sum]
    rw [Finset.sum_eq_zero, smul_zero]
    intro a _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_subst_eq_zero (hσ y a b) (hσ0 y a b) (hbe y)
  have hκS : killCompl e S = (sg z / 2) • ∑ a : Fin N0, ∑ b : Fin N1,
      subst (fun s : ZMod 2 => if s = 0 then
          (X ((0 : ZMod 1), a, b) : MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[p])
        else C (ep z) * X ((0 : ZMod 1), a, b)) (be z) := by
    rw [hSdef, map_sum, Finset.sum_eq_single z]
    · rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [killCompl_subst e (hσ z a b)]
      congr 1
      funext s
      split_ifs
      · rw [he, killCompl_X_one, if_pos rfl]
      · rw [map_mul, killCompl_C, he, killCompl_X_one, if_pos rfl]
    · intro y _ hy
      rw [map_smul, map_sum]
      rw [Finset.sum_eq_zero, smul_zero]
      intro a _
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro b _
      rw [killCompl_subst e (hσ y a b)]
      have h0 : (fun s : ZMod 2 => killCompl e (if s = 0 then
          (X (y, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])
            else C (ep y) * X (y, a, b))) = 0 := by
        funext s
        have hx : killCompl e (X (y, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) = 0 := by
          rw [he, killCompl_X_one, if_neg hy]
        split_ifs
        · rw [hx]; rfl
        · rw [map_mul, hx, mul_zero]; rfl
      rw [h0, subst_zero_of_constantCoeff_zero (hbe y)]
    · intro h; exact absurd (Finset.mem_univ z) h
  have h1 := congrArg (killCompl e) hEq
  rw [killCompl_subst e hA, map_mul, killCompl_subst e hL] at h1
  rw [restr1_eq_killCompl, ← he, killCompl_eq_subst e Th, subst_comp_subst_apply hρ hB]
  have eA : (fun v : Pl D × Fin N0 × Fin N1 => subst (fun v : ZMod 1 × Fin N0 × Fin N1 =>
      (C ep0 * jetLogG p 1 v : MvPowerSeries _ ℂ_[p])) (killCompl e (X v : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]))) =
      fun v => killCompl e (C ep0 * logPl D p v) := by
    funext v
    rw [he, subst_killCompl_X_one p z hB, map_mul, killCompl_C, killCompl_logPl p hn]
    split_ifs <;> simp
  rw [eA, h1]
  congr 1
  have eL : (fun v : Pl D × Fin N0 × Fin N1 => killCompl e (logPl D p v)) =
      fun v => subst (jetLogG p 1 (β := Fin N0 × Fin N1)) (killCompl e (X v : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])) := by
    funext v
    rw [he, subst_killCompl_X_one p z hJ, killCompl_logPl p hn]
  rw [eL, ← subst_comp_subst_apply hρ hJ, ← killCompl_eq_subst e, killCompl_expS e S hS, hκS]
end PI.OrbJet
