-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.linear_programming_input_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:15.828668+00:00
-- url     : https://prove2.me/submissions/78cc280a-7fe9-4818-997d-8c0da6c6888f

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_b4.hex_fe.Thm_Formalism_MainNotions_G_Joints_LPprime_cast
import Theorems.hex_3f.hex_71.Thm_Formalism_MainNotions_G_Joints_period_eq_addOrderOf_class_zero
import Theorems.hex_87.hex_ac.Thm_Formalism_MainNotions_G_Joints_Nv_eq_card
import Theorems.hex_9a.hex_c4.Thm_Formalism_MainNotions_G_Joints_inBand_of_inBand0
import Theorems.hex_06.hex_d9.Thm_Formalism_CountingSumsFrames_Top_kapI
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions
set_option maxHeartbeats 2000000
open Classical
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts)
    (h6 : Formalism.MainNotions.AuxBlock8.adm6 D L K) (h7 : Formalism.MainNotions.AuxBlock8.adm7 D L X K) (hStd : StdSubAt D) (hBC : LPBaseChange)
    (hI : HypIAt D L X K) (hII : HypIIAt D L X K) (hrho : rho D K L.sc ≤ rhoB D K L.sc) :
    Formalism.MainNotions.CornerGLContinuity.OrbitLatticeBounds D L X Y K := by
  intro hT hLT u w hg
  dsimp only
  intro t0 ht0
  simp only [VV] at ht0
  split_ifs at ht0 with hcs
  swap
  · exact absurd ht0 (Finset.notMem_empty _)
  obtain ⟨hcand, -⟩ := hcs
  have hgood := ht0
  obtain ⟨hrep, hGood⟩ := Finset.mem_filter.1 ht0
  obtain ⟨hmm, -, hc, hr, -, -, horb⟩ := hLT u w hg
  obtain ⟨hn', hpos⟩ := horb t0 hrep
  have hk := hT.gat_k u w hg
  have hc0 : IsResidueClassZero D (D.what₂.places.resChar w) := hcand.2.2.1
  set v := Y.vOf u w hg t0 with hv
  have hm : D.R.k - 1 = (D.gat u w hg).P.m := by omega
  refine LPprime_cast hn'.symm hm ((D.gat u w hg).P.lam0 v) ?_

  have hcl : (Y.Fl u w hg).c ≤ ⌊cG L⌋₊ := Nat.le_floor hc
  have hmemTT : ∀ s : Fin (addOrderOf (hP D (D.what₂.places.resChar w))),
      (Fin.cast hn'.symm s ∈ (Y.Fl u w hg).TT v ↔ s ∈ topsPos D (D.what₂.places.resChar w) t0) := by
    intro s
    rw [(hpos (Fin.cast hn'.symm s)).2.1]
    simp only [topsPos, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]
  have hbase : IsBaseWeight (topsPos D (D.what₂.places.resChar w) t0) (wPos D (D.what₂.places.resChar w) t0 (aL L)) (wPos D (D.what₂.places.resChar w) t0 (bL L)) ⌊cG L⌋₊
      (fun (s : Fin (addOrderOf (hP D (D.what₂.places.resChar w)))) (i : Fin (D.R.k - 1 + 1)) =>
        (D.gat u w hg).P.lam0 v (Fin.cast hn'.symm s) (Fin.cast (by rw [hm]) i)) := by
    intro s
    have hB := (Y.Fl u w hg).base v (Fin.cast hn'.symm s)
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have hs' := (hmemTT s).2 hs
      obtain ⟨h0, hl, hmid⟩ := hB.1 hs'
      obtain ⟨ha, hb⟩ := (hpos (Fin.cast hn'.symm s)).2.2.1 hs'
      refine ⟨?_, ?_, fun i hi0 him => ?_⟩
      · have e : (Fin.cast (by rw [hm]) (0 : Fin (D.R.k - 1 + 1)) : Fin ((D.gat u w hg).P.m + 1)) = 0 := Fin.ext rfl
        simp only [e, h0, ha, wPos, Fin.val_cast]
      · have e : (Fin.cast (by rw [hm]) (Fin.last (D.R.k - 1)) : Fin ((D.gat u w hg).P.m + 1)) = Fin.last (D.gat u w hg).P.m :=
          Fin.ext (by simp [hm])
        simp only [e, hl, hb, wPos, Fin.val_cast]
      · exact (hmid _ (by simpa using hi0) (by simp only [Fin.val_cast]; omega)).trans (by exact_mod_cast hcl)
    · have hs' : Fin.cast hn'.symm s ∉ (Y.Fl u w hg).TT v := fun h => hs ((hmemTT s).1 h)
      exact fun i => (hB.2 hs' _).trans (by exact_mod_cast hcl)
  have hdom : IsDominant (fun (s : Fin (addOrderOf (hP D (D.what₂.places.resChar w)))) (i : Fin (D.R.k - 1 + 1)) =>
      (D.gat u w hg).P.lam0 v (Fin.cast hn'.symm s) (Fin.cast (by rw [hm]) i)) := by
    intro s a b hab
    exact ((D.gat u w hg).P.dom v (Fin.cast hn'.symm s)) ((Fin.cast_le_cast _).2 hab)
  obtain ⟨Os, Ks, _, _, _, _, _, ιs, js, ws, φ, φK, hcomp, hfin, hSs, hι, hj, hw⟩ := hStd u w hg v
  have hSet := hSs
  rw [hn'] at hSet
  have hSetR : HidaSetting (D.what₂.places.resChar w) (addOrderOf (hP D (D.what₂.places.resChar w))) ((D.gat u w hg).P.W v)
      ((D.gat u w hg).P.Qq v) (D.gat u w hg).O (D.gat u w hg).Kf (φK.comp ιs) ((D.gat u w hg).P.σ v) (φ.comp js) (φ ws) := by
    rw [hι, hj, hw, ← hn']; exact (D.gat u w hg).P.setting v
  rw [← hι, ← hw]
  refine hBC _ _ _ _ Os Ks _ _ ιs _ js ws φ φK hcomp hfin hSet.1 hSetR _ _ _ _ _ _ _ ?_
  have hNv : Nv X (D.what₂.places.resChar w) t0 = (topsPos D (D.what₂.places.resChar w) t0).card := Nv_eq_card X hc0 hrep
  have hnP : nP D (D.what₂.places.resChar w) = addOrderOf (hP D (D.what₂.places.resChar w)) := period_eq_addOrderOf_class_zero hc0
  by_cases hp0 : ((D.what₂.places.resChar w : ℕ) : ℝ) < L.sc.p0 D.R.k
  · obtain ⟨h1, h2, h3, h4, hwin, hbnd, h13, hr2, hN1, hrY, hpL, h256, hk3, hkLa, hsz⟩ := hII _ hcand hp0 t0 hgood
    have hrr : (D.gat u w hg).P.r = rG L.sc := by rw [hr, if_pos hp0]
    rw [hrr]
    have htv : tv X K (aL L) (bL L) (D.what₂.places.resChar w) t0 = tIIf K L (D.what₂.places.resChar w) (addOrderOf (hP D (D.what₂.places.resChar w))) (topsPos D (D.what₂.places.resChar w) t0).card := by
      unfold tv; rw [if_pos hp0, hnP, hNv]
    have hDp : Dp K L (D.what₂.places.resChar w) = DIIf K L (D.what₂.places.resChar w) (addOrderOf (hP D (D.what₂.places.resChar w))) := by unfold Dp; rw [if_pos hp0, hnP]
    have hkap : kapv X K (aL L) (bL L) (D.what₂.places.resChar w) t0 = kapIIf K L (topsPos D (D.what₂.places.resChar w) t0).card := by
      unfold kapv kapLoc; rw [if_pos hp0]
    rw [htv, hDp, hkap]
    exact h6 (D.what₂.places.resChar w) (addOrderOf (hP D (D.what₂.places.resChar w))) ((D.gat u w hg).P.W v) ((D.gat u w hg).P.Qq v) Os Ks ιs ((D.gat u w hg).P.σ v) js ws hSet
      (topsPos D (D.what₂.places.resChar w) t0) hGood h1 h2 h3 h4 hp0 (wPos D (D.what₂.places.resChar w) t0 (aL L)) (wPos D (D.what₂.places.resChar w) t0 (bL L)) hwin hbnd _ hbase hdom
      h13 hr2 hN1 hrY hpL h256 hk3 hkLa hsz
  · have hp0' : L.sc.p0 D.R.k ≤ ((D.what₂.places.resChar w : ℕ) : ℝ) := le_of_not_gt hp0
    obtain ⟨h2, h3, hHI, hwin⟩ := hI _ hcand hp0' t0 hgood
    have hrr : (D.gat u w hg).P.r = 1 := by rw [hr, if_neg hp0]
    rw [hrr]
    have htv : tv X K (aL L) (bL L) (D.what₂.places.resChar w) t0 =
        tIf K L (D.what₂.places.resChar w) (addOrderOf (hP D (D.what₂.places.resChar w))) (topsPos D (D.what₂.places.resChar w) t0) (wPos D (D.what₂.places.resChar w) t0 (aL L)) (wPos D (D.what₂.places.resChar w) t0 (bL L)) := by
      unfold tv; rw [if_neg hp0]
    have hDp : Dp K L (D.what₂.places.resChar w) = DIf K L (D.what₂.places.resChar w) (addOrderOf (hP D (D.what₂.places.resChar w))) := by unfold Dp; rw [if_neg hp0, hnP]
    have hkap : kapv X K (aL L) (bL L) (D.what₂.places.resChar w) t0 =
        X.kapI (D.what₂.places.resChar w) (addOrderOf (hP D (D.what₂.places.resChar w))) (topsPos D (D.what₂.places.resChar w) t0) (wPos D (D.what₂.places.resChar w) t0 (aL L)) (wPos D (D.what₂.places.resChar w) t0 (bL L)) := by
      unfold kapv kapLoc; rw [if_neg hp0]
    rw [htv, hDp, hkap]
    exact h7 (D.what₂.places.resChar w) (addOrderOf (hP D (D.what₂.places.resChar w))) ((D.gat u w hg).P.W v) ((D.gat u w hg).P.Qq v) Os Ks ιs ((D.gat u w hg).P.σ v) js ws hSet
      (topsPos D (D.what₂.places.resChar w) t0) hGood h2 h3 hp0' hcand.2.1 (fun h0 => hcand.2.2.2.2 hp0' (inBand_of_inBand0 hrho h0)) hHI (wPos D (D.what₂.places.resChar w) t0 (aL L))
      (wPos D (D.what₂.places.resChar w) t0 (bL L)) hwin _ hbase hdom
end Formalism.MainNotions.G.Joints
