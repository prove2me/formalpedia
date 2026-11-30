-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.levFactsAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:45:04.2808+00:00
-- url     : https://prove2.me/submissions/e4a95686-b7ce-47a1-8f7a-19034467c4ec

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Theorems.hex_c3.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_S
import Theorems.hex_b3.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_level_bounds
import Theorems.hex_35.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_cap_zero
import Theorems.hex_a1.hex_a2.Thm_Formalism_MainNotions_ColumnSystems_Pf_cap_succ
import Theorems.hex_ed.hex_c2.Thm_Formalism_MainNotions_ColumnSystems_Pf_levW
import Theorems.hex_b1.hex_af.Thm_Formalism_MainNotions_ColumnSystems_Pf_levE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc H : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (hR : FirstRowsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) : LevFactsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  unfold LevFactsAt
  intro X _ hD hI hc j m hm rz ry hdig z hz
  have hrows := hR X hD hI hc j m hm rz ry hdig z hz
  obtain ⟨b, ⟨jl, jp⟩, ka⟩ := z
  obtain ⟨⟨hK, hrz, hry⟩, hlev, hch, -⟩ := hz
  dsimp only at hrows hK hrz hry hlev hch ⊢
  have hA : ∀ i, coarseA X.p (X.seg C0 CE1 CE2 j) (digitBlock rz ry) i = coarseA X.p (X.seg C0 CE1 CE2 j) b i := by
    intro i
    rw [← hrz]
    rfl
  have hC : ∀ i, coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) i =
      coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b i := by
    intro i
    rw [← hry]
    rfl
  have hL := level_bounds X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) m b jl jp hlev
  refine ⟨cap_zero X.p (X.seg C0 CE1 CE2 j) b, ?_, fun a => rfl, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i c hc0 => (hrows.1 i c hc0).1, fun i c hc0 => (hrows.1 i c hc0).2, hrows.2⟩
  · rw [← cap_zero X.p (X.seg C0 CE1 CE2 j) b]
    obtain ⟨hk0, hst⟩ := hch
    have e := hst ⟨0, by omega⟩
    rw [if_pos (show ((BD C0 CE1 CE2 X j m b).lettersAt jl jp).vec ⟨0, by omega⟩ = true from rfl)] at e
    have c0 : (0 : Fin X.m).val = 0 := by simp
    have e1 := e.1 0
    have e0 : Fin.castSucc (⟨0, by omega⟩ : Fin (2 * segS X.TT j + 1)) = 0 := Fin.ext (by simp)
    rw [e0, hk0] at e1
    simp only [Pi.zero_apply] at e1
    have e2 : ka (Fin.succ ⟨0, by omega⟩) 0 ≤ cap X.p (X.seg C0 CE1 CE2 j) b 0 := by
      rcases Nat.eq_zero_or_pos (segS X.TT j) with hs | hs
      · have h3 := hrows.2 0 c0
        have e3 : Fin.last (2 * segS X.TT j + 1) = Fin.succ ⟨0, by omega⟩ :=
          Fin.ext (by show 2 * segS X.TT j + 1 = 1; omega)
        rw [e3, congrArg (cap X.p (X.seg C0 CE1 CE2 j) b) hs] at h3
        exact h3
      · exact (hrows.1 ⟨0, hs⟩ 0 c0).1
    exact le_trans e1 e2
  · rw [hA i, levW]
    have key : (if i.val < (X.seg C0 CE1 CE2 j).sigma then b.w i else b.o i) ≤
        coarseA X.p (X.seg C0 CE1 CE2 j) b i := by
      split_ifs with hi
      · exact (hK.2.2.1 i hi).2.1
      · exact (hK.2.1 i (by omega)).1
    have := Nat.sub_le (if i.val < (X.seg C0 CE1 CE2 j).sigma then b.w i else b.o i)
      (jE (X.seg C0 CE1 CE2 j) jl i.val)
    exact_mod_cast this.trans key
  · rw [hA i, cap_succ, levW]
    have key : (if i.val < (X.seg C0 CE1 CE2 j).sigma then b.w i else b.o i) - jE (X.seg C0 CE1 CE2 j) jl i.val ≤
        oEff (X.seg C0 CE1 CE2 j) b i := by
      unfold oEff
      split_ifs <;> omega
    omega
  · rw [hA i, hC i, cap_succ, levW, levE]
    unfold oEff
    by_cases hi : i.val < (X.seg C0 CE1 CE2 j).sigma
    · have h1 := (hK.2.2.1 i hi).2.2.1
      have h2 := jE_S (X.seg C0 CE1 CE2 j) jl hi
      simp only [hi, ↓reduceIte]
      omega
    · obtain ⟨h1, h1'⟩ := hL.1 i (by omega)
      simp only [hi, ↓reduceIte]
      omega
end Formalism.MainNotions.ColumnSystems.Pf
