-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.NH.nhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:09.687024+00:00
-- url     : https://prove2.me/submissions/b6643e75-d1fd-4155-8a78-94a8379624dd

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_12.hex_a8.Thm_Formalism_FourierDecayAlt_P_Dx2_NH_finrank_CV
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_37.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx2_rd_pos
import Theorems.hex_48.hex_ba.Thm_Formalism_FourierDecayAlt_P_Jx3_rd_pos
import Theorems.hex_71.hex_5d.Thm_Formalism_FourierDecayAlt_P_Jx3_semb_apply
import Theorems.hex_a8.hex_50.Thm_Formalism_FourierDecayAlt_P_Jx4_rd_pos
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_6e.hex_23.Thm_Formalism_FourierDecayAlt_P_S6x2_rd_pos
import Theorems.hex_11.hex_1b.Thm_Formalism_FourierDecayAlt_P_S6x5_covolume_scal
import Theorems.hex_ea.hex_4a.Thm_Formalism_FourierDecayAlt_P_S6x5_scalInv_apply
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_51.hex_ec.Thm_Formalism_FourierDecayAlt_P_block_frame
import Theorems.hex_7c.hex_54.Thm_Formalism_FourierDecayAlt_P_euclidean_frame
import Theorems.hex_60.hex_9b.Thm_Formalism_FourierDecayAlt_P_lattice_facts_general
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
noncomputable section
open MeasureTheory Module Formalism.FourierDecayAlt NumberField
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.NH
namespace Formalism.FourierDecayAlt.P.Dx2.NH
theorem _root_.solution : D.NhatCovol := by
  intro E _ _ _ hU g ν s hg
  obtain ⟨hd, hs, hc⟩ := Formalism.FourierDecayAlt.P.block_frame Formalism.FourierDecayAlt.P.lattice_facts_general
    Formalism.FourierDecayAlt.P.euclidean_frame E hU g ν s hg
  have hrd : 0 < S6.rd E := Formalism.FourierDecayAlt.P.Jx4.rd_pos E
  set c : ℝ := S6.rd E ^ (-ν) with hcdef
  have hc0 : c ≠ 0 := (zpow_pos hrd _).ne'
  have hci : c⁻¹ ≠ 0 := inv_ne_zero hc0
  set L := J.eLat E (S6.perLat E g ν s) c
  have : DiscreteTopology L := hd
  have : IsZLattice ℝ L := ⟨hs⟩
  have key : J.eLat E (S6.perLat E g ν s) 1 =
      ZLattice.comap ℝ L (Formalism.FourierDecayAlt.P.S6x5.scalInv (J.CV E) c⁻¹ hci).toLinearMap := by
    ext x
    simp only [J.eLat, ZLattice.comap, Submodule.mem_map, Submodule.mem_comap, L]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      show J.semb E c t = (Formalism.FourierDecayAlt.P.S6x5.scalInv (J.CV E) c⁻¹ hci) (J.semb E 1 t)
      rw [Formalism.FourierDecayAlt.P.S6x5.scalInv_apply, Formalism.FourierDecayAlt.P.Jx3.semb_apply, Formalism.FourierDecayAlt.P.Jx3.semb_apply, inv_inv, one_smul]
    · rintro ⟨t, ht, hx⟩
      refine ⟨t, ht, ?_⟩
      show J.semb E 1 t = x
      have hx' : J.semb E c t = c • x := by
        change J.semb E c t = (Formalism.FourierDecayAlt.P.S6x5.scalInv (J.CV E) c⁻¹ hci) x at hx
        rw [hx, Formalism.FourierDecayAlt.P.S6x5.scalInv_apply, inv_inv]
      rw [Formalism.FourierDecayAlt.P.Jx3.semb_apply] at hx'
      rw [Formalism.FourierDecayAlt.P.Jx3.semb_apply, one_smul]
      exact smul_right_injective _ hc0 hx'
  rw [key, Formalism.FourierDecayAlt.P.S6x5.covolume_scal volume L c⁻¹ hci, hc, finrank_CV]
  rw [hcdef, ← zpow_neg, neg_neg, abs_of_pos (zpow_pos hrd _), ← zpow_natCast, ← zpow_mul]
  push_cast
  ring_nf
end Formalism.FourierDecayAlt.P.Dx2.NH
