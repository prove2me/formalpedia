-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:52.855671+00:00
-- url     : https://prove2.me/submissions/684c2395-d679-4582-887f-1a389dccd1ef

import Definitions.hex_38.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpV
import Definitions.hex_98.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DworkExponentialRestrictions
import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9e.hex_1d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_psubst
import Theorems.hex_ab.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_subst
import Theorems.hex_cc.hex_7b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_expK_add
import Theorems.hex_db.hex_8b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lgF_const
import Theorems.hex_2e.hex_a6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_map_logF
import Theorems.hex_d1.hex_9e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_expK_zero
import Theorems.hex_06.hex_b8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_const
import Theorems.hex_eb.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_neg
import Theorems.hex_32.hex_81.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_ren
import Theorems.hex_9c.hex_52.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_sub
import Theorems.hex_70.hex_a8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_sum
import Theorems.hex_df.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_map_expK
import Theorems.hex_0b.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_subst_expK
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_75.hex_8a.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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


section
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Reduce
variable (p : ℕ) [hp : Fact p.Prime]
private theorem subst_C_mul_lgF_eq_C_mul_X_of_inverse (K' : Type) [Field K'] [Algebra (K0 p) K'] (vp : K') (μ : PowerSeries K')
    (h0 : PowerSeries.constantCoeff μ = 0)
    (h1 : (PowerSeries.subst μ (lamF p vp) : PowerSeries K') = PowerSeries.X) :
    (PowerSeries.subst (PowerSeries.C vp * μ) (lgF K' p) : PowerSeries K') =
      PowerSeries.C vp * PowerSeries.X := by
  have hμ : PowerSeries.HasSubst μ := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have hl0 : PowerSeries.coeff 0 (lgF K' p) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact lgF_const p K'
  have hr : PowerSeries.rescale vp (lgF K' p) = PowerSeries.C vp * lamF p vp := by
    ext n
    rcases n with _ | n
    · rw [PowerSeries.coeff_rescale, hl0, PowerSeries.coeff_C_mul]
      simp [lamF, hl0]
    · simp [lamF, PowerSeries.coeff_rescale, pow_succ]
      ring
  have hs : (PowerSeries.subst μ (vp • PowerSeries.X : PowerSeries K') : PowerSeries K') =
      PowerSeries.C vp * μ := by
    rw [PowerSeries.subst_smul hμ, PowerSeries.subst_X hμ, PowerSeries.smul_eq_C_mul]
  rw [← hs, ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' vp) hμ,
    ← PowerSeries.rescale_eq_subst, hr, PowerSeries.subst_mul hμ, h1, PowerSeries.subst_C]
  rfl
private theorem subst_C_mul_map_eq_subst_tOf_map_inParam {σ τ : Type} [Finite σ] (K' : Type) [Field K'] [Algebra (K0 p) K'] (vp : K')
    (μ : PowerSeries K') (h0 : PowerSeries.constantCoeff μ = 0)
    (hLL : (PowerSeries.subst (PowerSeries.C vp * μ) (lgF K' p) : PowerSeries K') =
      PowerSeries.C vp * PowerSeries.X)
    (L : σ → MvPowerSeries τ K') (hL0 : ∀ i, MvPowerSeries.constantCoeff (L i) = 0)
    (f : MvPowerSeries σ (K0 p)) :
    MvPowerSeries.subst (fun i => MvPowerSeries.C vp * L i) (MvPowerSeries.map (algebraMap (K0 p) K') f) =
      MvPowerSeries.subst (tOf vp μ L) (MvPowerSeries.map (algebraMap (K0 p) K') (inParam p f)) := by
  have hlog : PowerSeries.constantCoeff (logF p) = 0 := by
    have h2 := lgF_const p K'
    rw [← map_logF p K', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map] at h2
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (algebraMap (K0 p) K').injective (by simpa using h2)
  have ha : MvPowerSeries.HasSubst
      (fun i : σ => PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries σ (K0 p)) (logF p)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i =>
      PowerSeries.constantCoeff_subst_eq_zero (by simp) _ hlog
  have hb : MvPowerSeries.HasSubst
      (fun i : σ => PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries σ K') (lgF K' p)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i =>
      PowerSeries.constantCoeff_subst_eq_zero (by simp) _ (lgF_const p K')
  have hT0 : ∀ i, MvPowerSeries.constantCoeff (tOf vp μ L i) = 0 := fun i =>
    PowerSeries.constantCoeff_subst_eq_zero (hL0 i) _ (by simp [h0])
  have hT : MvPowerSeries.HasSubst (tOf vp μ L) := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
  have hmap : (fun i : σ => MvPowerSeries.map (algebraMap (K0 p) K')
      (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries σ (K0 p)) (logF p))) =
      fun i => PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries σ K') (lgF K' p) := by
    funext i
    rw [PowerSeries.map_subst (PowerSeries.HasSubst.X i), MvPowerSeries.map_X, map_logF]
  unfold inParam
  rw [MvPowerSeries.map_subst ha, hmap, MvPowerSeries.subst_comp_subst_apply hb hT]
  congr 1
  funext i
  have hXi : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X i : MvPowerSeries σ K')) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
  have hCμ : PowerSeries.HasSubst (PowerSeries.C vp * μ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [h0])
  have hLi : PowerSeries.HasSubst (L i) := PowerSeries.HasSubst.of_constantCoeff_zero (hL0 i)
  change _ = MvPowerSeries.subst (tOf vp μ L)
    (MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X i : MvPowerSeries σ K')) (lgF K' p))
  rw [MvPowerSeries.subst_comp_subst_apply hXi hT]
  simp only [MvPowerSeries.subst_X hT]
  change _ = PowerSeries.subst (PowerSeries.subst (L i) (PowerSeries.C vp * μ)) (lgF K' p)
  rw [← PowerSeries.subst_comp_subst_apply hCμ hLi, hLL, PowerSeries.subst_mul hLi,
    PowerSeries.subst_C, PowerSeries.subst_X hLi]
private theorem exists_expK_neg_eq_map_of_expK_eq_one_add {ι : Type} (z : MvPowerSeries ι (K0 p)) (hz0 : MvPowerSeries.constantCoeff z = 0)
    (h : MvPowerSeries ι (WW p)) (hh : MvPowerSeries.constantCoeff h = 0)
    (hz : expK z = 1 + MvPowerSeries.map (algebraMap (WW p) (K0 p)) h) :
    ∃ w : MvPowerSeries ι (WW p), expK (-z) = MvPowerSeries.map (algebraMap (WW p) (K0 p)) w := by
  haveI := charZero_K' p (K0 p)
  refine ⟨MvPowerSeries.invOfUnit (1 + h) 1, ?_⟩
  have h1 : (1 + h) * MvPowerSeries.invOfUnit (1 + h) 1 = 1 :=
    MvPowerSeries.mul_invOfUnit _ _ (by simp [hh])
  have h2 : expK (-z) * expK z = 1 := by
    rw [← expK_add (by simp [hz0]) hz0, neg_add_cancel, th_expK_zero]
  calc expK (-z) = expK (-z) * (MvPowerSeries.map (algebraMap (WW p) (K0 p)) ((1 + h) *
        MvPowerSeries.invOfUnit (1 + h) 1)) := by rw [h1, map_one, mul_one]
    _ = (expK (-z) * expK z) * MvPowerSeries.map (algebraMap (WW p) (K0 p))
        (MvPowerSeries.invOfUnit (1 + h) 1) := by rw [map_mul, map_add, map_one, ← hz, mul_assoc]
    _ = _ := by rw [h2, one_mul]
end Reduce
variable {p : ℕ} [hp : Fact p.Prime]
end Formalism.MainNotions.FormalGroupSystem.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {σ τ A : Type} [Finite σ] [Fintype A] (a b : A → σ) (be : MvPowerSeries (Fin 2) (K0 p))
    (hbe0 : MvPowerSeries.constantCoeff be = 0) (c c' : K0 p)
    (hG0 : MvPowerSeries.constantCoeff (Gser p c c') = 0) (hβ : A → E0 p (inParam p be - Gser p c c'))
    (Ph : MvPowerSeries σ (K0 p))
    (hPh : Simeq p Ph (∑ x : A, sub2 p be (MvPowerSeries.X (a x)) (MvPowerSeries.X (b x))))
    (K' : Type) [Field K'] [Algebra (K0 p) K'] (vp : K') (μ : PowerSeries K')
    (h0 : PowerSeries.constantCoeff μ = 0) (hμ : ∀ n, PowerSeries.coeff n μ ∈ Rp p K' vp)
    (h1 : (PowerSeries.subst μ (lamF p vp) : PowerSeries K') = PowerSeries.X)
    (L : σ → MvPowerSeries τ K') (hL0 : ∀ i, MvPowerSeries.constantCoeff (L i) = 0)
    (hL : ∀ i, IntR (Rp p K' vp) (L i)) :
    ∃ V' : MvPowerSeries τ K', IntR (Rp p K' vp) V' ∧
      MvPowerSeries.subst (fun i => MvPowerSeries.C vp * L i)
          (MvPowerSeries.map (algebraMap (K0 p) K') (expS p (-Ph))) =
        MvPowerSeries.subst (tOf vp μ L) (expK (-(MvPowerSeries.map (algebraMap (K0 p) K')
          (∑ x : A, ren ![a x, b x] (Gser p c c'))))) * V' := by
  classical
  haveI := charZero_K' p (K0 p)
  have hlog : PowerSeries.constantCoeff (logF p) = 0 := by
    have h2 := lgF_const p K'
    rw [← map_logF p K', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map] at h2
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (algebraMap (K0 p) K').injective (by simpa using h2)
  have hT0 : ∀ i, MvPowerSeries.constantCoeff (tOf vp μ L i) = 0 := fun i =>
    PowerSeries.constantCoeff_subst_eq_zero (hL0 i) _ (by simp [h0])
  have hT : MvPowerSeries.HasSubst (tOf vp μ L) := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
  have hTint : ∀ i, IntR (Rp p K' vp) (tOf vp μ L i) := fun i =>
    IntR_psubst (hL0 i) (hL i) (fun n => by
      rw [PowerSeries.coeff_C_mul]
      exact Subring.mul_mem _ (Subring.subset_closure (Or.inr rfl)) (hμ n))
  have hren : ∀ (φ : Fin 2 → σ), MvPowerSeries.HasSubst
      (fun k : Fin 2 => (MvPowerSeries.X (φ k) : MvPowerSeries σ (K0 p))) := fun φ =>
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun k => by simp
  have hren0 : ∀ (φ : Fin 2 → σ) (f : MvPowerSeries (Fin 2) (K0 p)), MvPowerSeries.constantCoeff f = 0 →
      MvPowerSeries.constantCoeff (ren φ f) = 0 := fun φ f hf =>
    MvPowerSeries.constantCoeff_subst_eq_zero (hren φ) (fun k => by simp) hf
  have hsubren : ∀ x, sub2 p be (MvPowerSeries.X (a x) : MvPowerSeries σ (K0 p)) (MvPowerSeries.X (b x)) =
      ren ![a x, b x] be := by
    intro x; unfold sub2 ren; congr 1; funext k; fin_cases k <;> rfl
  have hS0 : MvPowerSeries.constantCoeff
      (∑ x : A, sub2 p be (MvPowerSeries.X (a x) : MvPowerSeries σ (K0 p)) (MvPowerSeries.X (b x))) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun x _ => by rw [hsubren]; exact hren0 _ _ hbe0
  have hPh0 : MvPowerSeries.constantCoeff Ph = 0 := by
    have h3 := hPh.1; rw [map_sub, hS0, sub_zero] at h3; exact h3
  have hy0 : MvPowerSeries.constantCoeff (inParam p be - Gser p c c') = 0 := by
    rw [map_sub, th_inParam_const p hbe0, hG0, sub_zero]
  have hInS : inParam p (∑ x : A, sub2 p be (MvPowerSeries.X (a x) : MvPowerSeries σ (K0 p))
      (MvPowerSeries.X (b x))) = ∑ x : A, ren ![a x, b x] (inParam p be) := by
    rw [th_inParam_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsubren, th_inParam_ren]
  have hY : ∑ x : A, ren ![a x, b x] (inParam p be - Gser p c c') =
      ∑ x : A, ren ![a x, b x] (inParam p be) - ∑ x : A, ren ![a x, b x] (Gser p c c') := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold ren; rw [MvPowerSeries.subst_sub (hren _)]
  have hdecomp : inParam p (-Ph) = -(∑ x : A, ren ![a x, b x] (Gser p c c')) +
      -((inParam p Ph - inParam p (∑ x : A, sub2 p be (MvPowerSeries.X (a x) : MvPowerSeries σ (K0 p))
        (MvPowerSeries.X (b x)))) + ∑ x : A, ren ![a x, b x] (inParam p be - Gser p c c')) := by
    rw [th_inParam_neg, hY, hInS]; ring
  have hGs0 : MvPowerSeries.constantCoeff (∑ x : A, ren ![a x, b x] (Gser p c c')) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun x _ => hren0 _ _ hG0
  have hE0 : MvPowerSeries.constantCoeff (inParam p Ph - inParam p (∑ x : A, sub2 p be
      (MvPowerSeries.X (a x) : MvPowerSeries σ (K0 p)) (MvPowerSeries.X (b x)))) = 0 := by
    rw [map_sub, th_inParam_const p hPh0, th_inParam_const p hS0, sub_zero]
  have hY0 : MvPowerSeries.constantCoeff (∑ x : A, ren ![a x, b x] (inParam p be - Gser p c c')) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun x _ => hren0 _ _ hy0
  have hinExp : ∀ f : MvPowerSeries σ (K0 p), MvPowerSeries.constantCoeff f = 0 →
      inParam p (expK f) = expK (inParam p f) := fun f hf => by
    unfold inParam
    exact th_subst_expK _ (fun i => PowerSeries.constantCoeff_subst_eq_zero (by simp) _ hlog) hf
  have hneg0 : ∀ {ι : Type} (f : MvPowerSeries ι (K0 p)), MvPowerSeries.constantCoeff f = 0 →
      MvPowerSeries.constantCoeff (-f) = 0 := fun f hf => by simp [hf]
  set E := inParam p Ph - inParam p (∑ x : A, sub2 p be (MvPowerSeries.X (a x) : MvPowerSeries σ (K0 p))
    (MvPowerSeries.X (b x))) with hEdef
  set Y := ∑ x : A, ren ![a x, b x] (inParam p be - Gser p c c') with hYdef
  set Gs := ∑ x : A, ren ![a x, b x] (Gser p c c') with hGsdef
  have hWE : ∃ w : MvPowerSeries σ (WW p), expK (-E) = MvPowerSeries.map (algebraMap (WW p) (K0 p)) w := by
    obtain ⟨h, hh0, hh⟩ := hPh.2
    refine exists_expK_neg_eq_map_of_expK_eq_one_add p E hE0 h hh0 ?_
    rw [hEdef, ← th_inParam_sub]; exact hh
  have hWY : ∃ w : MvPowerSeries σ (WW p), expK (-Y) = MvPowerSeries.map (algebraMap (WW p) (K0 p)) w := by
    have hprod : ∀ s : Finset A, expK (-(∑ x ∈ s, ren ![a x, b x] (inParam p be - Gser p c c'))) =
        ∏ x ∈ s, expK (-(ren ![a x, b x] (inParam p be - Gser p c c'))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [th_expK_zero]
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.prod_insert hx, neg_add,
          expK_add (hneg0 _ (hren0 _ _ hy0))
            (hneg0 _ (by rw [map_sum]; exact Finset.sum_eq_zero fun _ _ => hren0 _ _ hy0)), ih]
    rw [hYdef, hprod]
    refine Finset.prod_induction _ (fun F => ∃ w : MvPowerSeries σ (WW p),
      F = MvPowerSeries.map (algebraMap (WW p) (K0 p)) w) ?_ ⟨1, by simp⟩ ?_
    · rintro F1 F2 ⟨w1, rfl⟩ ⟨w2, rfl⟩; exact ⟨w1 * w2, by rw [map_mul]⟩
    · intro x _
      obtain ⟨hyc, h, hh0, hh⟩ := hβ x
      obtain ⟨w, hw⟩ := exists_expK_neg_eq_map_of_expK_eq_one_add p _ hyc h hh0 hh
      have hrenW : MvPowerSeries.HasSubst
          (fun k : Fin 2 => (MvPowerSeries.X (![a x, b x] k) : MvPowerSeries σ (WW p))) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun k => by simp
      refine ⟨ren ![a x, b x] w, ?_⟩
      have hn : -(ren ![a x, b x] (inParam p be - Gser p c c')) =
          ren ![a x, b x] (-(inParam p be - Gser p c c')) := by
        have h4 := map_neg (MvPowerSeries.substAlgHom (hren ![a x, b x])) (inParam p be - Gser p c c')
        simp only [MvPowerSeries.substAlgHom_apply] at h4
        unfold ren; exact h4.symm
      rw [hn]
      unfold ren
      rw [← th_subst_expK _ (fun k => by simp) (hneg0 _ hy0), hw, MvPowerSeries.map_subst hrenW]
      simp only [MvPowerSeries.map_X]
  obtain ⟨wE, hwE⟩ := hWE
  obtain ⟨wY, hwY⟩ := hWY
  refine ⟨MvPowerSeries.subst (tOf vp μ L) (MvPowerSeries.map (algebraMap (K0 p) K')
    (MvPowerSeries.map (algebraMap (WW p) (K0 p)) (wE * wY))), ?_, ?_⟩
  · refine IntR_subst _ hT0 hTint ?_
    intro n
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
    exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
  · rw [subst_C_mul_map_eq_subst_tOf_map_inParam p K' vp μ h0 (subst_C_mul_lgF_eq_C_mul_X_of_inverse p K' vp μ h0 h1) L hL0]
    change MvPowerSeries.subst (tOf vp μ L)
      (MvPowerSeries.map (algebraMap (K0 p) K') (inParam p (expK (-Ph)))) = _
    rw [hinExp _ (hneg0 _ hPh0), hdecomp,
      expK_add (hneg0 _ hGs0) (hneg0 _ (by rw [map_add, hE0, hY0, add_zero])),
      neg_add, expK_add (hneg0 _ hE0) (hneg0 _ hY0), hwE, hwY, ← map_mul,
      map_mul, MvPowerSeries.subst_mul hT, th_map_expK, map_neg]
end Formalism.MainNotions.FormalGroupSystem.Pf
