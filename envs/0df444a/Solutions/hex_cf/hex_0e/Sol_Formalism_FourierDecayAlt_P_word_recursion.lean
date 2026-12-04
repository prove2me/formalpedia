-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.word_recursion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:28:28.075469+00:00
-- url     : https://prove2.me/submissions/03788fda-db85-47fb-9b41-4e5aadac8fd1

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_TLA_W4_free_bTA
import Theorems.hex_b1.hex_dc.Thm_Formalism_FourierDecayAlt_P_TLA_W4_bTA_cons
import Theorems.hex_c6.hex_a9.Thm_Formalism_FourierDecayAlt_P_TLA_W4_prod_ins
import Theorems.hex_b9.hex_ef.Thm_Formalism_FourierDecayAlt_P_TLA_W4_comm_io_of
import Theorems.hex_c5.hex_7d.Thm_Formalism_FourierDecayAlt_P_TLA_W4_key
import Theorems.hex_ab.hex_da.Thm_Formalism_FourierDecayAlt_P_TLA_W4_ops_comm
import Theorems.hex_4e.hex_8e.Thm_Formalism_FourierDecayAlt_P_TLA_W4_gens_Zc
import Theorems.hex_1d.hex_80.Thm_Formalism_FourierDecayAlt_P5_HerA_frameAlg
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_c8.hex_c9.Thm_Formalism_FourierDecayAlt_P_Fr10_freeOf2_mul
import Theorems.hex_33.hex_c2.Thm_Formalism_FourierDecayAlt_P_Fr10_free_io
import Theorems.hex_3c.hex_12.Thm_Formalism_FourierDecayAlt_P_Fr10_free_l
import Theorems.hex_de.hex_96.Thm_Formalism_FourierDecayAlt_P_Fr10_free_m
import Theorems.hex_7c.hex_10.Thm_Formalism_FourierDecayAlt_P_Fr10_free_mul
import Theorems.hex_9f.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr10_free_one
import Theorems.hex_d0.hex_d5.Thm_Formalism_FourierDecayAlt_P_Fr10_free_zero
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_Fr10_io_mul
import Theorems.hex_93.hex_ee.Thm_Formalism_FourierDecayAlt_P_Fr4_freeOf2_matrix_entries
import Theorems.hex_2d.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr4_freeOf2_mul
import Theorems.hex_64.hex_76.Thm_Formalism_FourierDecayAlt_P_Fr4_free_io
import Theorems.hex_bb.hex_4f.Thm_Formalism_FourierDecayAlt_P_Fr4_free_l
import Theorems.hex_61.hex_2a.Thm_Formalism_FourierDecayAlt_P_Fr4_free_m
import Theorems.hex_ff.hex_38.Thm_Formalism_FourierDecayAlt_P_Fr4_free_mul
import Theorems.hex_30.hex_85.Thm_Formalism_FourierDecayAlt_P_Fr4_free_one
import Theorems.hex_45.hex_37.Thm_Formalism_FourierDecayAlt_P_Fr4_free_zero
import Theorems.hex_5a.hex_84.Thm_Formalism_FourierDecayAlt_P_Fr5_free_io
import Theorems.hex_dc.hex_bc.Thm_Formalism_FourierDecayAlt_P_Fr5_free_l
import Theorems.hex_38.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_free_mul
import Theorems.hex_02.hex_78.Thm_Formalism_FourierDecayAlt_P_Fr5_free_one
import Theorems.hex_16.hex_c8.Thm_Formalism_FourierDecayAlt_P_Fr5_free_zero
import Theorems.hex_72.hex_e3.Thm_Formalism_FourierDecayAlt_P_Fr5_io_mul
import Theorems.hex_98.hex_f1.Thm_Formalism_FourierDecayAlt_P_Fr6_free_l
import Theorems.hex_8f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr6_io_mul
import Theorems.hex_4e.hex_a8.Thm_Formalism_FourierDecayAlt_P_Fr7_freeOf2_mul
import Theorems.hex_cc.hex_b8.Thm_Formalism_FourierDecayAlt_P_Fr7_free_io
import Theorems.hex_cb.hex_73.Thm_Formalism_FourierDecayAlt_P_Fr7_free_mul
import Theorems.hex_7c.hex_29.Thm_Formalism_FourierDecayAlt_P_Fr7_free_one
import Theorems.hex_87.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr7_free_zero
import Theorems.hex_01.hex_c5.Thm_Formalism_FourierDecayAlt_P_Fr7_io_mul
import Theorems.hex_ff.hex_17.Thm_Formalism_FourierDecayAlt_P_Fr8_free_io
import Theorems.hex_f3.hex_76.Thm_Formalism_FourierDecayAlt_P_Fr8_free_mul
import Theorems.hex_09.hex_31.Thm_Formalism_FourierDecayAlt_P_Fr8_free_one
import Theorems.hex_79.hex_d5.Thm_Formalism_FourierDecayAlt_P_Fr8_free_zero
import Theorems.hex_d6.hex_3d.Thm_Formalism_FourierDecayAlt_P_Fr8_io_mul
import Theorems.hex_88.hex_41.Thm_Formalism_FourierDecayAlt_P_Fr9_freeOf2_matrix_entries
import Theorems.hex_26.hex_fa.Thm_Formalism_FourierDecayAlt_P_Fr9_free_l
import Theorems.hex_74.hex_dd.Thm_Formalism_FourierDecayAlt_P_Fr9_free_m
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_28.hex_2c.Thm_Formalism_FourierDecayAlt_P_Wd10_freeOf2_mul
import Theorems.hex_22.hex_e1.Thm_Formalism_FourierDecayAlt_P_Wd10_free_mul
import Theorems.hex_6d.hex_40.Thm_Formalism_FourierDecayAlt_P_Wd10_free_one
import Theorems.hex_17.hex_d9.Thm_Formalism_FourierDecayAlt_P_Wd10_free_zero
import Theorems.hex_50.hex_eb.Thm_Formalism_FourierDecayAlt_P_Wd11_freeOf2_mul
import Theorems.hex_48.hex_78.Thm_Formalism_FourierDecayAlt_P_Wd11_free_io
import Theorems.hex_b3.hex_e3.Thm_Formalism_FourierDecayAlt_P_Wd11_free_mul
import Theorems.hex_b8.hex_5c.Thm_Formalism_FourierDecayAlt_P_Wd11_free_one
import Theorems.hex_59.hex_82.Thm_Formalism_FourierDecayAlt_P_Wd11_free_zero
import Theorems.hex_24.hex_c8.Thm_Formalism_FourierDecayAlt_P_Wd11_io_mul
import Theorems.hex_de.hex_2c.Thm_Formalism_FourierDecayAlt_P_Wd4_freeOf2_mul
import Theorems.hex_46.hex_54.Thm_Formalism_FourierDecayAlt_P_Wd5_freeOf2_mul
import Theorems.hex_db.hex_09.Thm_Formalism_FourierDecayAlt_P_Wd5_free_io
import Theorems.hex_e2.hex_9d.Thm_Formalism_FourierDecayAlt_P_Wd5_free_mul
import Theorems.hex_8a.hex_e2.Thm_Formalism_FourierDecayAlt_P_Wd5_free_one
import Theorems.hex_c4.hex_cc.Thm_Formalism_FourierDecayAlt_P_Wd5_free_zero
import Theorems.hex_b6.hex_42.Thm_Formalism_FourierDecayAlt_P_Wd6_io_mul
import Theorems.hex_44.hex_4a.Thm_Formalism_FourierDecayAlt_P_Wd7_freeOf2_mul
import Theorems.hex_74.hex_9b.Thm_Formalism_FourierDecayAlt_P_Wd7_free_io
import Theorems.hex_27.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd7_free_mul
import Theorems.hex_52.hex_35.Thm_Formalism_FourierDecayAlt_P_Wd7_free_one
import Theorems.hex_d3.hex_61.Thm_Formalism_FourierDecayAlt_P_Wd7_free_zero
import Theorems.hex_f5.hex_cc.Thm_Formalism_FourierDecayAlt_P_Wd8_comm_Ts
import Theorems.hex_c8.hex_b3.Thm_Formalism_FourierDecayAlt_P_Wd8_comm_Ts_star
import Theorems.hex_74.hex_d5.Thm_Formalism_FourierDecayAlt_P_Wd8_io_mul
import Theorems.hex_42.hex_fa.Thm_Formalism_FourierDecayAlt_P_Wd9_freeOf2_mul
import Theorems.hex_55.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd9_free_one
import Theorems.hex_03.hex_0e.Thm_Formalism_FourierDecayAlt_P_Wd9_free_zero
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_cd.hex_8d.Thm_Formalism_FourierDecayAlt_P_frame_free_of_new_position
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_position_insertion_free_compat
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.Fr4 Formalism.FourierDecayAlt.P.TLA.W4
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : WordStep := by
  intro A S _ _ _ _ _ _ r L st l w h hA e
  have hnd : l.intersection_update_fsHerm_neg_one ∉ w.map Letter.intersection_update_fsHerm_neg_one ∧ (w.map Letter.intersection_update_fsHerm_neg_one).Nodup :=
    List.nodup_cons.mp (by simpa only [List.map_cons] using hA.1)
  have hAw : admitted st w := ⟨hnd.2, fun l' h' => hA.2.1 l' (by simp [h']), fun l' h' => hA.2.2.1 l' (by simp [h']),
    (List.pairwise_cons.mp hA.2.2.2).2⟩
  have hre : star l.pt = l.pt := hA.2.1 l (by simp)
  have hfree : (ofWord L st w).Free l.intersection_update_fsHerm_neg_one := Formalism.FourierDecayAlt.P.frame_free_of_new_position A S r L st w l.intersection_update_fsHerm_neg_one hnd.1
  have hG : FreeOf l.intersection_update_fsHerm_neg_one ((ofWord L st w).F * bTA L w) := free_mul hfree.2.2.1 (free_bTA L w hnd.1)
  have hFz : ∀ x y, (ofWord L st w).F x y ∈ Zc L := fun x y =>
    (P5.HerA.frameAlg L st h.starLev h.start (gens_Zc h) w hAw x y).1

  have hV : ((List.finRange r).reverse.map fun i => (vlet (sit L i) l : SlopeTestRemainingChoices S A)).prod =
      ins l.intersection_update_fsHerm_neg_one (lift0 ((List.finRange r).reverse.map fun i => Wd8.lm l (sit L i)).prod) :=
    prod_ins l.intersection_update_fsHerm_neg_one (fun i => Wd8.lm l (sit L i)) _
  have hFV : Commute (ofWord L st w).F
      (ins l.intersection_update_fsHerm_neg_one (lift0 ((List.finRange r).reverse.map fun i => Wd8.lm l (sit L i)).prod)) := by
    rw [← hV]
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    refine (Formalism.FourierDecayAlt.P.position_insertion_free_compat ℂ A S l.intersection_update_fsHerm_neg_one _).2 _ hfree.2.2.1 fun j k => ?_
    show Commute _ (io (Wd8.lm l (sit L i) j k))
    apply comm_io_of
    intro x y
    unfold Wd8.lm
    split_ifs
    · exact (Wd8.comm_Ts (RingHom.id A) (fun k r => Algebra.commutes k r) (sit L i) _
        (ops_comm (hFz x y) i) l.pt j k).symm
    · exact (Wd8.comm_Ts_star (RingHom.id A) (fun k r => Algebra.commutes k r) (sit L i) _
        (ops_comm (hFz x y) i) l.pt j k).symm
  rw [bTA_cons L h.star_p h.star_c h.star_ci l w hnd.1, hV]
  by_cases hp : l.plus
  · have hT : ((List.finRange r).reverse.map fun i => Wd8.lm l (sit L i)).prod = L.Tprod l.pt := by
      unfold LevelData.Tprod
      rw [List.ofFn_eq_map, List.map_reverse]
      congr 2
      refine List.map_congr_left fun i _ => ?_
      simp [Wd8.lm, hp, Ts, sit, LevelData.Tl, Formalism.YangianSpanCharacter.T.Tm]
    rw [hT] at hFV ⊢
    have eF : (ofWord L st (l :: w)).F = ins l.intersection_update_fsHerm_neg_one (!![io L.ζi, 0; 0, io L.ζbi] *
        !![1, 0; io L.GG * (ofWord L st w).l L l.pt, io L.GG]) * (ofWord L st w).F := by
      simp [ofWord, hp, FrameData.plus]
    rw [eF]
    refine key _ (freeOf2_mul (freeOf2_matrix_entries (free_io _ _) (free_zero _) (free_zero _) (free_io _ _))
      (freeOf2_matrix_entries (free_one _) (free_zero _) (free_mul (free_io _ _) (free_l L hfree _)) (free_io _ _))) hG hFV _ ?_ ?_ e
    · simp [letterCol, hp, aP, LevelData.Ar, Matrix.mul_apply, Fin.sum_univ_two, lift0, Wd8.io_mul]
    · simp [letterCol, hp, LevelData.Ar, LevelData.Br, Matrix.mul_apply, Fin.sum_univ_two, lift0, Wd8.io_mul,
        mul_add, mul_assoc]
  · have hT : ((List.finRange r).reverse.map fun i => Wd8.lm l (sit L i)).prod = L.Tvprod l.pt := by
      unfold LevelData.Tvprod
      rw [List.ofFn_eq_map, List.map_reverse]
      congr 2
      refine List.map_congr_left fun i _ => ?_
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [Wd8.lm, hp, Ts, sit, LevelData.Tvl, Formalism.YangianSpanCharacter.T.Tm, h.star_p, h.star_c, h.star_ci, ← algebraMap_star_comm,
          hre, sub_eq_add_neg]
    rw [hT] at hFV ⊢
    have eF : (ofWord L st (l :: w)).F = ins l.intersection_update_fsHerm_neg_one (!![io L.ζbi, 0; 0, io L.ζi] *
        !![1, 0; io L.GG * (ofWord L st w).m L l.pt, io L.GG]) * (ofWord L st w).F := by
      simp [ofWord, hp, FrameData.minus]
    rw [eF]
    refine key _ (freeOf2_mul (freeOf2_matrix_entries (free_io _ _) (free_zero _) (free_zero _) (free_io _ _))
      (freeOf2_matrix_entries (free_one _) (free_zero _) (free_mul (free_io _ _) (free_m L hfree _)) (free_io _ _))) hG hFV _ ?_ ?_ e
    · simp [letterCol, hp, aM, LevelData.Avr, Matrix.mul_apply, Fin.sum_univ_two, lift0, Wd8.io_mul]
    · simp [letterCol, hp, LevelData.Avr, LevelData.Bvr, Matrix.mul_apply, Fin.sum_univ_two, lift0, Wd8.io_mul,
        mul_add, mul_assoc]
end Formalism.FourierDecayAlt.P
