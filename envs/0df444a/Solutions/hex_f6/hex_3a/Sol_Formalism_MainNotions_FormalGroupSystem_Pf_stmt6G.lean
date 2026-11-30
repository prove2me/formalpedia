-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.stmt6G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:57:58.080546+00:00
-- url     : https://prove2.me/submissions/218a4837-d53b-4403-b077-fbdac902951f

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_84.hex_d9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_foldY_nil
import Theorems.hex_d9.hex_1a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_svc_p_ne_zero
import Theorems.hex_55.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_map_smul_id
import Theorems.hex_11.hex_cb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vUnit_eq
import Theorems.hex_d3.hex_5a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_coreT
import Theorems.hex_f6.hex_ac.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yProd_eq
import Theorems.hex_a2.hex_0c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_SvG_cast
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_30.hex_1d.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg__aa089eac1f2c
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
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
open Formalism.BasicNotions
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) :
    RamifiedSublatticeVolumeOfAdmissible D L X Y K := by
  intro hA u w hg cStar
  obtain ⟨h9, h12, h13, -⟩ := hA u w hg
  dsimp only
  intro hsand hm hinj hLP hsat hSig
  have v0 : Fin (D.gat u w hg).P.nV := Y.vOf u w hg 0
  have hp0 := svc_p_ne_zero (D.gat u w hg) v0
  by_cases hE : Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w) = ∅
  · have htau : tauP X K (aL L) (bL L) (D.what₂.places.resChar w) = 0 := by
      unfold tauP
      rw [if_pos hE]
    have hio : ioP X K (aL L) (bL L) (D.what₂.places.resChar w) = 0 := by
      unfold ioP
      rw [dif_neg]
      rw [hE]
      simp
    have hNP : NP X Y K u w hg = (D.gat u w hg).M ⊓ Y.Vram u w hg := by
      apply le_antisymm
      · intro x hx
        refine ⟨?_, hx.2⟩
        have h1 := hx.1.2
        rw [map_smul_id] at h1
        exact Submodule.smul_le_right h1
      · intro x hx
        refine ⟨⟨?_, ?_⟩, hx.2⟩
        · apply Submodule.subset_span
          refine ⟨∅, Finset.empty_subset _, x, hx.1, ?_⟩
          rw [yProd_eq, hE]
          simp [foldY_nil]
        · rw [htau]
          exact ⟨x, hx.1, by simp⟩
    rw [hNP, htau, hio]
    refine ⟨?_, 0, ?_, by simp⟩
    · intro x hx
      exact ⟨x, hx, by simp⟩
    · have htop : Submodule.comap ((D.gat u w hg).M ⊓ Y.Vram u w hg).subtype
          ((D.gat u w hg).M ⊓ Y.Vram u w hg) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hx⟩ -
        exact hx
      rw [htop]
      simp
  · have hne : (Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w)).Nonempty :=
      Finset.nonempty_iff_ne_empty.2 hE
    have hVV : Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w) =
        goodReps X (D.what₂.places.resChar w) := by
      unfold Formalism.MainNotions.G.VV at hE ⊢
      split_ifs at hE ⊢ with h
      · rfl
      · exact absurd rfl hE
    have hSigEq : Sig X K (aL L) (bL L) (D.what₂.places.resChar w) = (D.R.m : ℝ) *
        ∑ t0 ∈ Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w),
          kapv X K (aL L) (bL L) (D.what₂.places.resChar w) t0 := by
      rw [hVV]
      rfl
    have htauN : tauP X K (aL L) (bL L) (D.what₂.places.resChar w) =
        ((X.ep (D.what₂.places.resChar w) + ∑ t0 ∈ Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w),
          D.R.m * (⌈tv X K (aL L) (bL L) (D.what₂.places.resChar w) t0⌉₊ + Dp K L (D.what₂.places.resChar w) + 1) : ℕ) : ℝ) := by
      unfold tauP
      rw [if_neg hE]
      push_cast
      rfl
    have hτ : ⌈tauP X K (aL L) (bL L) (D.what₂.places.resChar w)⌉.toNat =
        X.ep (D.what₂.places.resChar w) + ∑ t0 ∈ Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w),
          D.R.m * (⌈tv X K (aL L) (bL L) (D.what₂.places.resChar w) t0⌉₊ + Dp K L (D.what₂.places.resChar w) + 1) := by
      rw [htauN, Int.ceil_natCast, Int.toNat_natCast]
    have hκ : ∀ t0 ∈ Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w),
        0 ≤ kapv X K (aL L) (bL L) (D.what₂.places.resChar w) t0 := fun t0 ht0 =>
      kappa_nonneg' (D.gat u w hg) _ _ _ cStar _ (hLP t0 ht0)
    obtain ⟨hincl, l, hl, hb⟩ := coreT D (D.gat u w hg) (Y.vOf u w hg)
      (Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w)) (X.ep (D.what₂.places.resChar w)) D.R.m
      (Dp K L (D.what₂.places.resChar w)) cStar
      (fun t0 => ⌈tv X K (aL L) (bL L) (D.what₂.places.resChar w) t0⌉₊)
      (fun t0 => ⌈Formalism.MainNotions.G.Sv X K (aL L) (bL L) (D.what₂.places.resChar w) t0⌉.toNat)
      (fun t0 => kapv X K (aL L) (bL L) (D.what₂.places.resChar w) t0) (Y.Vram u w hg)
      hsand.1 hsand.2 h9 h12.1 h12.2 h13 hm hinj hLP hsat hSig _ hτ
      (Submodule.span (D.gat u w hg).O {F' | ∃ VV' ⊆ Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w),
        ∃ F ∈ (D.gat u w hg).M, F' = yProd Y u w hg VV'
          ((((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ^
            (∑ t0 ∈ Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w) \ VV',
              ⌈Formalism.MainNotions.G.Sv X K (aL L) (bL L) (D.what₂.places.resChar w) t0⌉.toNat)) • F)})
      (by simp only [yProd_eq])
    refine ⟨hincl, l, hl, hb.trans ?_⟩
    rw [vUnit_eq _ hp0, hτ, ← htauN]
    have hio : ioP X K (aL L) (bL L) (D.what₂.places.resChar w) =
        2 * Sig X K (aL L) (bL L) (D.what₂.places.resChar w) *
          (Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w)).sup' hne
            (fun t0 => Formalism.MainNotions.G.Sv X K (aL L) (bL L) (D.what₂.places.resChar w) t0) := by
      unfold ioP
      rw [dif_pos hne]
    have hsup : (((Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w)).sup
        (fun t0 => ⌈Formalism.MainNotions.G.Sv X K (aL L) (bL L) (D.what₂.places.resChar w) t0⌉.toNat) : ℕ) : ℝ) ≤
        (Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w)).sup' hne
                  (fun t0 => Formalism.MainNotions.G.Sv X K (aL L) (bL L) (D.what₂.places.resChar w) t0) := by
      obtain ⟨t1, ht1, hs⟩ := Finset.exists_mem_eq_sup _ hne
        (fun t0 => ⌈Formalism.MainNotions.G.Sv X K (aL L) (bL L) (D.what₂.places.resChar w) t0⌉.toNat)
      rw [hs, SvG_cast]
      exact Finset.le_sup' (fun t0 => Formalism.MainNotions.G.Sv X K (aL L) (bL L) (D.what₂.places.resChar w) t0) ht1
    rw [hio, hSigEq]
    have hs0 : 0 ≤ (D.R.m : ℝ) * ∑ t0 ∈ Formalism.MainNotions.G.VV X K (aL L) (bL L) (D.what₂.places.resChar w),
          kapv X K (aL L) (bL L) (D.what₂.places.resChar w) t0 :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg hκ)
    have hmul := mul_le_mul_of_nonneg_left hsup hs0
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b := _) (c := _) ?_
      (Nat.cast_nonneg (α := ℝ) _)) (Nat.cast_nonneg (α := ℝ) _)) (le_of_eq (mul_assoc _ _ _).symm)
    linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
