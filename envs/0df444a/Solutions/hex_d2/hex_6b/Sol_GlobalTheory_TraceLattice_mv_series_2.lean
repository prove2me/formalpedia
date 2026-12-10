-- Prove2me | solution 2 for GlobalTheory.TraceLattice.mv_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:48:45.959853+00:00
-- url     : https://prove2.me/submissions/b0ef51ac-5fba-4bef-9d5d-d0ae9b61e93b

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionShortThetaSeriesRootOfUnityMul
import Definitions.hex_9d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelCoverDatumSimilitudeAdjointTransport
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetCharacterReductionInvariant
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Theorems.hex_5f.hex_af.Thm_GlobalTheory_TraceLattice_exists_rightMul
import Theorems.hex_87.hex_fa.Thm_GlobalTheory_TraceLattice_char_eq_one_of_detOne
import Theorems.hex_a4.hex_f9.Thm_GlobalTheory_TraceLattice_exists_isSeries
import Theorems.hex_e5.hex_40.Thm_GlobalTheory_TraceLattice_exists_const
import Theorems.hex_35.hex_5b.Thm_GlobalTheory_TraceLattice_not_three_dvd_level
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_05.hex_51.Thm_Formalism_L2_Theta_ThetaTied_exists_const
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_56.hex_68.Thm_GlobalTheory_CMSpreadCompare_exists_const
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_FamIntAt_exists_const
import Theorems.hex_f5.hex_43.Thm_GlobalTheory_FrameLift_exists_const
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_6f.hex_51.Thm_GlobalTheory_OnTies_IsRightMul_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_24.hex_05.Thm_GlobalTheory_RigidLinearisation_exists_const
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_6f.hex_43.Thm_GlobalTheory_ShortMove_rank_eq
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_2d.hex_b3.Thm_GlobalTheory_T_actLev_full_level_group_framedPoints
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceLattice
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.ShortMove
open scoped TensorProduct
variable {D : D7}
variable {j : ℕ} {w : WeightFamilies.Wt D j}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.TraceLattice
theorem _root_.solution (T : Full D) (hT : LawsFull T) (hj : InR D j) (hxi : TwistTrivialOnRational T j) (hw : D.R.r ≤ w.n)
    {γ : LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l} (hγ : DetOne γ) {Λ N P x x' f f'}
    (hG : GoodDatum T.toTop j w Λ N P) (hx : IsRightMul γ x' x) (hf : IsSeries T.toTop j w Λ N P x f)
    (hf' : IsSeries T.toTop j w Λ N P x' f') : mv T.toTop j γ f = f' := by
  choose u hu0 hu using exists_const (w := w) T hT hj hxi hw
  rw [hu γ _ _ _ _ _ _ _ hG hx hf hf']
  by_cases h0 : f' = 0
  · rw [h0, smul_zero]
  have hAct := GlobalTheory.T.actLev_full_level_group_framedPoints D T.Q j (rank_eq hT.p.pins hj) hT.p.pins.2.1.2
  have hmul : ∀ a b, u (a * b) = u a * u b := fun a b => by
    obtain ⟨x₁, r₁, a₁⟩ := exists_rightMul a hf'.1
    obtain ⟨x₂, r₂, a₂⟩ := exists_rightMul b a₁
    obtain ⟨f₁, s₁⟩ := exists_isSeries hT.sh hj hG a₁
    obtain ⟨f₂, s₂⟩ := exists_isSeries hT.sh hj hG a₂
    have e : mv T.toTop j (a * b) f₂ = mv T.toTop j a (mv T.toTop j b f₂) :=
      actL_mul _ _ _ hAct.total hAct.func hAct.mul a b s₂.2.1.1
    rw [hu _ _ _ _ _ _ _ _ hG (r₁.mul r₂) s₂ hf', hu _ _ _ _ _ _ _ _ hG r₂ s₂ s₁, map_smul,
      hu _ _ _ _ _ _ _ _ hG r₁ s₁ hf', smul_smul, mul_comm] at e
    exact smul_left_injective _ h0 e
  have h1 := char_eq_one_of_detOne (not_three_dvd_level hT.p)
    (MonoidHom.mk' (fun a => Units.mk0 (u a) (hu0 a)) fun a b => Units.ext (hmul a b)) hγ
  rw [show u γ = 1 from congrArg Units.val h1, one_smul]
end GlobalTheory.TraceLattice
