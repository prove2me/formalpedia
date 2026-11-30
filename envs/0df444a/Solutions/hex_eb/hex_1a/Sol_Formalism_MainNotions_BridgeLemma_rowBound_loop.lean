-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.rowBound_loop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:59:51.063582+00:00
-- url     : https://prove2.me/submissions/b585042d-9442-4ca8-88b5-bf59e5a271f5

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_42.hex_d9.Thm_Formalism_MainNotions_BridgeLemma_placeWeight_nonneg
import Theorems.hex_f3.hex_aa.Thm_Formalism_MainNotions_BridgeLemma_pair_index_le_rank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {Bn Bd : ℕ → ℝ} {B1 : ℝ}
    (hn : ∀ s, 2 ≤ s → s ≤ D.R.k → RowBound X Y (clsND X s) (Bn s))
    (hd : ∀ s, 2 ≤ s → s ≤ D.R.k → RowBound X Y (clsDeg X s) (Bd s))
    (h1 : RowBound X Y clsOne B1) :
    RowBound X Y (loopP D.s) ((∑ s ∈ Finset.Icc 2 D.R.k, Bn s) + (∑ s ∈ Finset.Icc 2 D.R.k, Bd s) + B1) := by
  intro S hS
  set M := massRows D Y.F0 Y.what₂ * dimPi (hc := D.hcW) u with hM
  have key : ∀ p ∈ S, wP X p ≤
      (∑ s ∈ Finset.Icc 2 D.R.k, if clsND X s p then wP X p else 0) +
      (∑ s ∈ Finset.Icc 2 D.R.k, if clsDeg X s p then wP X p else 0) +
      (if clsOne p then wP X p else 0) := by
    intro p hp
    have h0 := placeWeight_nonneg X p
    have n1 : 0 ≤ ∑ s ∈ Finset.Icc 2 D.R.k, (if clsND X s p then wP X p else 0) :=
      Finset.sum_nonneg fun s _ => by split_ifs <;> simp [h0]
    have n2 : 0 ≤ ∑ s ∈ Finset.Icc 2 D.R.k, (if clsDeg X s p then wP X p else 0) :=
      Finset.sum_nonneg fun s _ => by split_ifs <;> simp [h0]
    have n3 : 0 ≤ (if clsOne p then wP X p else 0) := by split_ifs <;> simp [h0]
    obtain ⟨g1, g2, hc⟩ := hS p hp
    rcases hc with hc | ⟨a, b, c, d⟩
    · have hmem : D.s.s0 p ∈ Finset.Icc 2 D.R.k := Finset.mem_Icc.2 ⟨hc, pair_index_le_rank X p⟩
      by_cases hnd : ndP X p
      · have := Finset.single_le_sum (f := fun s => if clsND X s p then wP X p else 0)
          (fun s _ => by split_ifs <;> simp [h0]) hmem
        have hc1 : clsND X (D.s.s0 p) p := ⟨g1, g2, rfl, hnd⟩
        rw [if_pos hc1] at this
        linarith
      · have := Finset.single_le_sum (f := fun s => if clsDeg X s p then wP X p else 0)
          (fun s _ => by split_ifs <;> simp [h0]) hmem
        have hc1 : clsDeg X (D.s.s0 p) p := ⟨g1, g2, rfl, hnd⟩
        rw [if_pos hc1] at this
        linarith
    · have hc1 : clsOne p := ⟨g1, g2, a, b, c, d⟩
      rw [if_pos hc1]
      linarith
  calc ∑ p ∈ S, wP X p ≤ ∑ p ∈ S, ((∑ s ∈ Finset.Icc 2 D.R.k, if clsND X s p then wP X p else 0) +
      (∑ s ∈ Finset.Icc 2 D.R.k, if clsDeg X s p then wP X p else 0) +
      (if clsOne p then wP X p else 0)) := Finset.sum_le_sum key
    _ = (∑ s ∈ Finset.Icc 2 D.R.k, ∑ p ∈ S.filter (clsND X s), wP X p) +
        (∑ s ∈ Finset.Icc 2 D.R.k, ∑ p ∈ S.filter (clsDeg X s), wP X p) +
        ∑ p ∈ S.filter clsOne, wP X p := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm,
        Finset.sum_comm (s := S) (t := Finset.Icc 2 D.R.k)]
      simp only [Finset.sum_filter]
    _ ≤ (∑ s ∈ Finset.Icc 2 D.R.k, M * Bn s) + (∑ s ∈ Finset.Icc 2 D.R.k, M * Bd s) + M * B1 := by
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact Finset.sum_le_sum fun s hs => hn s (Finset.mem_Icc.1 hs).1 (Finset.mem_Icc.1 hs).2 _
          (fun p hp => (Finset.mem_filter.1 hp).2)
      · exact Finset.sum_le_sum fun s hs => hd s (Finset.mem_Icc.1 hs).1 (Finset.mem_Icc.1 hs).2 _
          (fun p hp => (Finset.mem_filter.1 hp).2)
      · exact h1 _ (fun p hp => (Finset.mem_filter.1 hp).2)
    _ = M * ((∑ s ∈ Finset.Icc 2 D.R.k, Bn s) + (∑ s ∈ Finset.Icc 2 D.R.k, Bd s) + B1) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
end Formalism.MainNotions.BridgeLemma
