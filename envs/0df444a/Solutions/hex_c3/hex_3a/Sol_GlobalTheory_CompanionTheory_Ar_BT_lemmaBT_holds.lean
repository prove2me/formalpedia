-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.lemmaBT_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:27:05.337054+00:00
-- url     : https://prove2.me/submissions/3b5e3e5f-6e76-43c3-b336-09de988c57b0

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_34.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrderNoetherianStatement
import Definitions.hex_d7.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueBtOrderEmbeddingStatement
import Definitions.hex_26.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingOpenImmersionStatement
import Definitions.hex_fb.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingIsoFiniteStatement
import Definitions.hex_e8.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqTopOfEtaleStatement
import Definitions.hex_8a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderComapHomStatement
import Definitions.hex_b0.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderBaseChangeGenericStatement
import Definitions.hex_f4.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionGroupEndomorphismLiftStatement
import Definitions.hex_99.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionGroupEtaleOfUnitStatement
import Definitions.hex_7b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionGroupFiniteOfProperStatement
import Definitions.hex_15.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDualToInvariantDifferentialsStatement
import Definitions.hex_7d.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderScalarExtensionStatement
import Definitions.hex_db.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHolds
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d4.hex_1b.Thm_GlobalTheory_CompanionTheory_Relay_btOrder_isHopfOrder_noetherian
import Theorems.hex_bb.hex_1b.Thm_GlobalTheory_T_btOrder_base_change_generic
import Theorems.hex_d7.hex_5e.Thm_GlobalTheory_T_btOrder_comap_hom
import Theorems.hex_c9.hex_1b.Thm_GlobalTheory_T_btOrder_embedding_iso_finite
import Theorems.hex_a7.hex_b5.Thm_GlobalTheory_T_btOrder_embedding_open_immersion
import Theorems.hex_ba.hex_6c.Thm_GlobalTheory_T_btOrder_eq_top_of_etale
import Theorems.hex_93.hex_51.Thm_GlobalTheory_T_btOrder_isHopfOrder_noetherian
import Theorems.hex_a9.hex_0c.Thm_GlobalTheory_T_existsUnique_btOrder_embedding
import Theorems.hex_36.hex_5c.Thm_GlobalTheory_T_exists_dual_to_invariant_differentials
import Theorems.hex_09.hex_3f.Thm_GlobalTheory_T_hopf_order_scalar_extension
import Theorems.hex_88.hex_9f.Thm_GlobalTheory_T_torsion_group_endomorphism_lift
import Theorems.hex_83.hex_7a.Thm_GlobalTheory_T_torsion_group_etale_of_unit
import Theorems.hex_5d.hex_06.Thm_GlobalTheory_T_torsion_group_finite_of_proper
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
namespace GlobalTheory.CompanionTheory.Ar.BT
theorem _root_.solution : LemmaBT := by
  unfold GlobalTheory.CompanionTheory.Ar.BT.LemmaBT
  intro R _ _ _ _ T _ _ Γ S G _ _ x N i hi hG
  refine ⟨GlobalTheory.T.btOrder_isHopfOrder_noetherian R T Γ, ?_,
    fun hN => GlobalTheory.T.btOrder_eq_top_of_etale R T Γ
      (GlobalTheory.T.torsion_group_etale_of_unit R T Γ S G x N i hi hG hN), ?_, ?_,
    fun L _ _ M => GlobalTheory.T.exists_dual_to_invariant_differentials R T Γ S G x N i hi hG L M⟩
  · obtain ⟨j, hj, -⟩ := GlobalTheory.T.existsUnique_btOrder_embedding R T Γ
    obtain ⟨hoi, htr⟩ := GlobalTheory.T.btOrder_embedding_open_immersion R T Γ j hj
    refine ⟨j, hj, hoi, htr, fun hP => ?_⟩
    exact GlobalTheory.T.btOrder_embedding_iso_finite R T Γ j hj
      (GlobalTheory.T.torsion_group_finite_of_proper R T Γ S G x N i hi hP)
  · intro a _ α hα f hf
    obtain ⟨a', _, ha'⟩ := GlobalTheory.T.torsion_group_endomorphism_lift R T Γ S G x N i hi a
    refine GlobalTheory.T.btOrder_comap_hom R T Γ T Γ a' α (fun t => ?_) f hf
    obtain ⟨_, _, hcancel, _⟩ := hi
    apply hcancel
    rw [Over.comp_left, Category.assoc, ha', hα t]
  · intro R' _ _ _ Γ' F hF
    obtain ⟨hd, hΓ'⟩ :=
      GlobalTheory.T.btOrder_base_change_generic R T Γ R' Γ' F hF
    obtain ⟨-, e, he⟩ := GlobalTheory.T.hopf_order_scalar_extension R T R' _
      (GlobalTheory.T.btOrder_isHopfOrder_noetherian R T Γ) hd
    rw [hΓ']
    exact ⟨e, he⟩
end GlobalTheory.CompanionTheory.Ar.BT
