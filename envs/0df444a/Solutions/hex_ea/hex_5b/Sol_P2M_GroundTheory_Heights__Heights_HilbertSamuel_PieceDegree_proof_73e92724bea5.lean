-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegree_proof_73e92724bea5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:15:57.963212+00:00
-- url     : https://prove2.me/submissions/e8f37236-7627-4104-9f59-ec49c61088aa

import Mathlib
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_76.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceIntegral
import Definitions.hex_27.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConjIntNum
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_bc.hex_ce.Def_GroundTheory_GlobalFields_ComplexMultiplication_ExistsRingEquivExtendOfIsTranscendenceBasis
import Definitions.hex_98.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPieceDegree
import Theorems.hex_63.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_zero_pieceIdeal_iff_c4792f560211
import Theorems.hex_57.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_pieceIdeal_map_7281e5d12a55
import Theorems.hex_bc.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_radical_map_conj_b9e81319ea40
import Theorems.hex_6f.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_exists_ringEquiv_comp_944feab98c6f
import Theorems.hex_67.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_piece_open_5fedd2b55ebb
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_3f.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_ptsIntegral_congr_mcPts_6069163e8079
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
open PieceDegreeAlt
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PieceDegree
theorem _root_.solution (hI : PieceIntegral.Statement) (hC : ConjIntNum.Statement) :
    PieceDegree.Statement := by
  intro K _ ι _ Ω _ F _ _ _ y D L sg sg' hP _ hL hex
  classical
  have hint : ∀ s : F →+* ℂ,
      ptsIntegral (mCoordIdeal y) (pot L) ({z | LiesOver y s z}.indicator fun _ => (1 : ℝ)) =
        NumbersDVR.intNum ℂ (pieceIdeal y s).radical (fun j => (L j).a) := by
    intro s
    rw [← hI K ι (mCoordIdeal y) D L (pieceIdeal y s) hP hL le_sup_left (piece_open hex s)]
    refine GroundTheory.Heights₂.Heights.Inter.DiagRAux.ptsIntegral_congr_mcPts _ (fun _ _ _ => rfl) fun z hz => ?_
    have hiff : z ∈ {z | LiesOver y s z} ↔ z ∈ {z | ∀ f ∈ pieceIdeal y s, eval z f = 0} := by
      simp only [Set.mem_ofPred_eq, zero_pieceIdeal_iff]
      exact ⟨fun h => ⟨hz.2, h⟩, fun h => h.2⟩
    by_cases h : LiesOver y s z
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.2 h'))]
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_comp sg sg'
  rw [hint, hint, ← hτ, ← pieceIdeal_map y sg τ, radical_map_conj]
  exact congrArg (fun x : ℤ => (x : ℝ)) (hC K ι ℂ τ (pieceIdeal y sg).radical D (fun j => (L j).a)).symm
end PieceDegree
end GroundTheory.Heights₂.Heights.HilbertSamuel
