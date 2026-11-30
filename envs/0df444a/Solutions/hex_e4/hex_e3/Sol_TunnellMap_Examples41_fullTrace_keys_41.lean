-- Prove2me | solution 1 for TunnellMap.Examples41.fullTrace_keys_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:24:11.664481+00:00
-- url     : https://prove2.me/submissions/f1898144-8bf4-4e0d-8986-0a55da0d056f

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Theorems.hex_45.hex_88.Thm_TunnellMap_Examples41_fullTrace_s1_41
import Theorems.hex_4a.hex_e6.Thm_TunnellMap_Examples41_fullTrace_s2_41
import Theorems.hex_0b.hex_34.Thm_TunnellMap_Examples41_fullTrace_s3_41
import Theorems.hex_09.hex_9b.Thm_TunnellMap_Examples41_fullTrace_s4_41
import Theorems.hex_47.hex_29.Thm_P2M_TunnellMap_orthogonalFrameExec_e__5f3ec14b19af
import Theorems.hex_ca.hex_34.Thm_P2M_TunnellMap_orthogonalFrameExec_e__63bfe0839bbf
import Theorems.hex_eb.hex_c3.Thm_P2M_TunnellMap_reduceFrame_e__0c16366f5bcb
import Theorems.hex_da.hex_99.Thm_P2M_TunnellMap_reduceFrame_e__3405bfd3c173
import Theorems.hex_b9.hex_1e.Thm_TunnellMap_BlockGen_remainingTrace_initial
import Theorems.hex_27.hex_42.Thm_TunnellMap_Examples41_primitiveDirection_x_one
import Theorems.hex_e4.hex_58.Thm_TunnellMap_Examples41_residual_key_table
import Theorems.hex_d1.hex_ff.Thm_TunnellMap_FreeInvolution_orbit_signAct
import Theorems.hex_17.hex_1e.Thm_TunnellMap_FreeInvolution_signAct_neg_one
import Theorems.hex_3a.hex_12.Thm_TunnellMap_FreeInvolution_signAct_one
import Theorems.hex_9c.hex_32.Thm_TunnellMap_FreeInvolution_signOf_canonicalRepresentative
import Theorems.hex_63.hex_06.Thm_TunnellMap_GloballyRanked_DAState_matchingOfTerminal_apply
import Theorems.hex_a1.hex_e6.Thm_TunnellMap_GloballyRanked_finalPartner_mem_proposalTargets
import Theorems.hex_98.hex_7c.Thm_TunnellMap_GloballyRanked_get_preferenceIndex
import Theorems.hex_fd.hex_e1.Thm_TunnellMap_GloballyRanked_insertEquiv_at_left
import Theorems.hex_21.hex_72.Thm_TunnellMap_GloballyRanked_insertEquiv_symm_at_right
import Theorems.hex_63.hex_99.Thm_TunnellMap_GloballyRanked_length_preferenceList
import Theorems.hex_2f.hex_25.Thm_TunnellMap_GloballyRanked_mem_preferenceList
import Theorems.hex_69.hex_3a.Thm_TunnellMap_OrderedGenerator_mem_orderedIndexList
import Theorems.hex_25.hex_63.Thm_TunnellMap_RecordDA_framesExec_apply
import Theorems.hex_77.hex_cc.Thm_TunnellMap_assemble_inl
import Theorems.hex_64.hex_e0.Thm_TunnellMap_assemble_inr
import Theorems.hex_f0.hex_dd.Thm_TunnellMap_directionKey_negTriple
import Theorems.hex_9c.hex_34.Thm_TunnellMap_directionKey_primitiveDirection
import Theorems.hex_24.hex_df.Thm_TunnellMap_dot_tau
import Theorems.hex_9a.hex_89.Thm_TunnellMap_evenEquiv_apply
import Theorems.hex_ba.hex_cc.Thm_TunnellMap_evenEquiv_symm_apply
import Theorems.hex_3b.hex_f9.Thm_TunnellMap_isqrtK_eq
import Theorems.hex_ae.hex_ed.Thm_TunnellMap_keyLeExec_iff
import Theorems.hex_96.hex_73.Thm_TunnellMap_keyLtExec_iff
import Theorems.hex_83.hex_08.Thm_TunnellMap_minusVector_neg_source
import Theorems.hex_9c.hex_a1.Thm_TunnellMap_minusVector_neg_target
import Theorems.hex_21.hex_f7.Thm_TunnellMap_orbit_canonicalAResidualRepresentative
import Theorems.hex_08.hex_3e.Thm_TunnellMap_orbit_canonicalBResidualRepresentative
import Theorems.hex_8b.hex_14.Thm_TunnellMap_orbit_signActA
import Theorems.hex_71.hex_78.Thm_TunnellMap_orbit_signActB
import Theorems.hex_44.hex_a9.Thm_TunnellMap_orthogonalFrameExec_z
import Theorems.hex_8f.hex_a5.Thm_TunnellMap_plusVector_neg_source
import Theorems.hex_9b.hex_55.Thm_TunnellMap_plusVector_neg_target
import Theorems.hex_4c.hex_45.Thm_TunnellMap_polynomialTriple_neg
import Theorems.hex_02.hex_7b.Thm_TunnellMap_polynomialTriple_triplePolynomial
import Theorems.hex_0d.hex_ec.Thm_TunnellMap_primitiveDirection_idem
import Theorems.hex_83.hex_a4.Thm_TunnellMap_primitiveDirection_negTriple
import Theorems.hex_53.hex_c2.Thm_TunnellMap_primitiveDirection_two_vsmul
import Theorems.hex_a3.hex_3c.Thm_TunnellMap_primitivePartTriple_negTriple
import Theorems.hex_71.hex_81.Thm_TunnellMap_primitivePartTriple_two_vsmul
import Theorems.hex_10.hex_07.Thm_TunnellMap_qForm_aLift
import Theorems.hex_4a.hex_52.Thm_TunnellMap_qForm_bLift
import Theorems.hex_52.hex_0c.Thm_TunnellMap_qForm_tau
import Theorems.hex_5b.hex_f8.Thm_TunnellMap_qForm_vsmul
import Theorems.hex_d5.hex_74.Thm_TunnellMap_reduceFrame_z
import Theorems.hex_6e.hex_c0.Thm_TunnellMap_representativeEdgeKey_neg_source
import Theorems.hex_16.hex_5e.Thm_TunnellMap_representativeEdgeKey_neg_target
import Theorems.hex_1d.hex_7b.Thm_TunnellMap_residualSourceLift_neg
import Theorems.hex_bd.hex_d8.Thm_TunnellMap_residualTargetLift_neg
import Theorems.hex_0d.hex_23.Thm_TunnellMap_signActA_neg_one
import Theorems.hex_42.hex_4b.Thm_TunnellMap_signActA_one
import Theorems.hex_8e.hex_62.Thm_TunnellMap_signActB_neg_one
import Theorems.hex_16.hex_91.Thm_TunnellMap_signActB_one
import Theorems.hex_e6.hex_6b.Thm_TunnellMap_tripleContent_negTriple
import Theorems.hex_84.hex_49.Thm_TunnellMap_tripleContent_orientDirection
import Theorems.hex_46.hex_de.Thm_TunnellMap_tripleContent_primitiveDirection
import Theorems.hex_c1.hex_be.Thm_TunnellMap_tripleContent_primitivePartTriple
import Theorems.hex_da.hex_e6.Thm_TunnellMap_tripleLexLtExec_iff
import Theorems.hex_e4.hex_ac.Thm_TunnellMap_triplePolynomial_coeff_one
import Theorems.hex_da.hex_cb.Thm_TunnellMap_triplePolynomial_coeff_two
import Theorems.hex_01.hex_72.Thm_TunnellMap_triplePolynomial_coeff_zero
import Theorems.hex_9e.hex_fa.Thm_TunnellMap_triplePolynomial_negTriple
import Theorems.hex_14.hex_4f.Thm_TunnellMap_triplePolynomial_vsmul
attribute [local simp] P2M_TunnellMap_orthogonalFrameExec_e__5f3ec14b19af
attribute [local simp] P2M_TunnellMap_orthogonalFrameExec_e__63bfe0839bbf
attribute [local simp] P2M_TunnellMap_reduceFrame_e__0c16366f5bcb
attribute [local simp] P2M_TunnellMap_reduceFrame_e__3405bfd3c173
attribute [local simp] TunnellMap.BlockGen.remainingTrace_initial
attribute [local simp] TunnellMap.Examples41.primitiveDirection_x_one
attribute [local simp] TunnellMap.FreeInvolution.orbit_signAct
attribute [local simp] TunnellMap.FreeInvolution.signAct_neg_one
attribute [local simp] TunnellMap.FreeInvolution.signAct_one
attribute [local simp] TunnellMap.FreeInvolution.signOf_canonicalRepresentative
attribute [local simp] TunnellMap.GloballyRanked.DAState.matchingOfTerminal_apply
attribute [local simp] TunnellMap.GloballyRanked.finalPartner_mem_proposalTargets
attribute [local simp] TunnellMap.GloballyRanked.get_preferenceIndex
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_at_left
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_symm_at_right
attribute [local simp] TunnellMap.GloballyRanked.length_preferenceList
attribute [local simp] TunnellMap.GloballyRanked.mem_preferenceList
attribute [local simp] TunnellMap.OrderedGenerator.mem_orderedIndexList
attribute [local simp] TunnellMap.RecordDA.framesExec_apply
attribute [local simp] TunnellMap.assemble_inl
attribute [local simp] TunnellMap.assemble_inr
attribute [local simp] TunnellMap.directionKey_negTriple
attribute [local simp] TunnellMap.directionKey_primitiveDirection
attribute [local simp] TunnellMap.dot_tau
attribute [local simp] TunnellMap.evenEquiv_apply
attribute [local simp] TunnellMap.evenEquiv_symm_apply
attribute [local simp] TunnellMap.isqrtK_eq
attribute [local simp] TunnellMap.keyLeExec_iff
attribute [local simp] TunnellMap.keyLtExec_iff
attribute [local simp] TunnellMap.minusVector_neg_source
attribute [local simp] TunnellMap.minusVector_neg_target
attribute [local simp] TunnellMap.orbit_canonicalAResidualRepresentative
attribute [local simp] TunnellMap.orbit_canonicalBResidualRepresentative
attribute [local simp] TunnellMap.orbit_signActA
attribute [local simp] TunnellMap.orbit_signActB
attribute [local simp] TunnellMap.orthogonalFrameExec_z
attribute [local simp] TunnellMap.plusVector_neg_source
attribute [local simp] TunnellMap.plusVector_neg_target
attribute [local simp] TunnellMap.polynomialTriple_neg
attribute [local simp] TunnellMap.polynomialTriple_triplePolynomial
attribute [local simp] TunnellMap.primitiveDirection_idem
attribute [local simp] TunnellMap.primitiveDirection_negTriple
attribute [local simp] TunnellMap.primitiveDirection_two_vsmul
attribute [local simp] TunnellMap.primitivePartTriple_negTriple
attribute [local simp] TunnellMap.primitivePartTriple_two_vsmul
attribute [local simp] TunnellMap.qForm_aLift
attribute [local simp] TunnellMap.qForm_bLift
attribute [local simp] TunnellMap.qForm_tau
attribute [local simp] TunnellMap.qForm_vsmul
attribute [local simp] TunnellMap.reduceFrame_z
attribute [local simp] TunnellMap.representativeEdgeKey_neg_source
attribute [local simp] TunnellMap.representativeEdgeKey_neg_target
attribute [local simp] TunnellMap.residualSourceLift_neg
attribute [local simp] TunnellMap.residualTargetLift_neg
attribute [local simp] TunnellMap.signActA_neg_one
attribute [local simp] TunnellMap.signActA_one
attribute [local simp] TunnellMap.signActB_neg_one
attribute [local simp] TunnellMap.signActB_one
attribute [local simp] TunnellMap.tripleContent_negTriple
attribute [local simp] TunnellMap.tripleContent_orientDirection
attribute [local simp] TunnellMap.tripleContent_primitiveDirection
attribute [local simp] TunnellMap.tripleContent_primitivePartTriple
attribute [local simp] TunnellMap.tripleLexLtExec_iff
attribute [local simp] TunnellMap.triplePolynomial_coeff_one
attribute [local simp] TunnellMap.triplePolynomial_coeff_two
attribute [local simp] TunnellMap.triplePolynomial_coeff_zero
attribute [local simp] TunnellMap.triplePolynomial_negTriple
attribute [local simp] TunnellMap.triplePolynomial_vsmul



set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (fullTrace s1 (framesExec squarefree41 s1)).map IncidentRecord.key =
        [representativeEdgeKey s1 t1, representativeEdgeKey s1 t3,
         representativeEdgeKey s1 t2, representativeEdgeKey s1 t4] ∧
      (fullTrace s2 (framesExec squarefree41 s2)).map IncidentRecord.key =
        [representativeEdgeKey s2 t1, representativeEdgeKey s2 t4,
         representativeEdgeKey s2 t2, representativeEdgeKey s2 t3] ∧
      (fullTrace s3 (framesExec squarefree41 s3)).map IncidentRecord.key =
        [representativeEdgeKey s3 t4, representativeEdgeKey s3 t2,
         representativeEdgeKey s3 t3, representativeEdgeKey s3 t1] ∧
      (fullTrace s4 (framesExec squarefree41 s4)).map IncidentRecord.key =
        [representativeEdgeKey s4 t3, representativeEdgeKey s4 t2,
         representativeEdgeKey s4 t4, representativeEdgeKey s4 t1] := by
  obtain ⟨k11, k13, k12, k14, k21, k24, k22, k23, k34, k32, k33, k31,
    k43, k42, k44, k41'⟩ := residual_key_table
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [fullTrace_s1_41, fullTrace_s2_41, fullTrace_s3_41, fullTrace_s4_41,
      List.map_cons, List.map_nil, k11, k13, k12, k14, k21, k24, k22, k23,
      k34, k32, k33, k31, k43, k42, k44, k41']
end TunnellMap.Examples41
