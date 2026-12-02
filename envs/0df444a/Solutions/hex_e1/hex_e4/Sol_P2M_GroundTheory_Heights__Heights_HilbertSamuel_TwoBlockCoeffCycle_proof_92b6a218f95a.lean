-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_proof_92b6a218f95a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:15:01.283386+00:00
-- url     : https://prove2.me/submissions/ac1249da-5810-41ec-83cb-f23bd32be86a

import Mathlib
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
import Definitions.hex_0e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockHorizDiv
import Definitions.hex_d9.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockTop
import Definitions.hex_e1.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricTransportSmooth
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
import Theorems.hex_8c.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_isSmoothHerm_blockLine_5ca015ccb7d1
import Theorems.hex_26.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_isMultiHomog_X_blk_2a1c0db2debf
import Theorems.hex_0b.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_isMultiHomog_twoBlockNum_25054ac2f39b
import Theorems.hex_64.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_twoBlockNum_not_mem_a055207fff43
import Theorems.hex_f8.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_twoBlockDen_not_mem_b9a189f4feee
import Theorems.hex_72.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_logNorm_eq_d7e30eb24a9b
import Theorems.hex_67.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_cycR_split_430388361500
import Theorems.hex_16.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_horiz_eq_fb0c4bdc52aa
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_bc.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_proof_3f3908ca59bd
import Theorems.hex_d1.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricTransportSmooth_proof_45b1b42827f1
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_37.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockTop_proof_662daa2b2333
import Theorems.hex_83.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockDegList_eq_af4f58ab6632
import Theorems.hex_17.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_vertR_eq_vertCycleNum_931547ae38c4
import Theorems.hex_3f.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_ptsIntegral_congr_mcPts_6069163e8079
import Theorems.hex_ae.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagR_proof_441a1a0d7a6f
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_AI_I2_recR_eq
import Theorems.hex_a5.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isInvMat_mul
import Theorems.hex_8e.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_eq_zero_iff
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open TwoBlockCoeffCycle
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace TwoBlockCoeffCycle
theorem _root_.solution (hA : CoordArithOfFnField.Statement) (hF : TwoBlockFnField.Statement)
    (hH : TwoBlockHorizDiv.Statement) : TwoBlockCoeffCycle.Statement := by
  classical
  intro D Ω _ _ κ _ I x B m m' c l hI hx hxi hB hm hm' hsp hl i hi

  obtain ⟨hFp, -⟩ := hF Ω κ x B hB
  have hxA : IsArithVar (mCoordIdeal (ι := GlobalTheory κ) x) (D + 1) := by
    rw [← coordIdeal_eq_mCoordIdeal]
    exact hx
  have hx0 : x ≠ 0 := fun h => hxi.ne_zero ⟨(), c⟩ (by rw [h]; rfl)
  obtain ⟨B', -, hB'⟩ := isInvMat_mul hB
  have hBx0 : matAct B x ≠ 0 := fun h => hx0 ((matAct_eq_zero_iff hB' x).mp h)
  obtain ⟨⟨⟨⟩, i₀⟩, hi₀⟩ := Function.ne_iff.mp hx0
  obtain ⟨⟨⟨⟩, i₁⟩, hi₁⟩ := Function.ne_iff.mp hBx0
  have hP : IsArithVar (twoBlockIdeal x (matAct B x)) (D + 1) :=
    hA Unit (GlobalTheory κ) (Fin 2) (FinTwoTypeFamily κ) Ω x (pair x (matAct B x)) (D + 1) ⟨0⟩
      (fun k => by
        fin_cases k
        · exact ⟨i₀, by simpa [pair] using hi₀⟩
        · exact ⟨i₁, by simpa [pair] using hi₁⟩) hFp.symm hxA
  have hms' : IsSmoothMetric m' := MetricTransportSmooth.proof κ B m m' hB hm hm'
  have hxc : x ⟨(), c⟩ ≠ 0 := hxi.ne_zero _

  set ii : Fin (D + 1) := ⟨i, Nat.lt_succ_of_le hi⟩ with hii
  set L' : Fin D → HermLine (FinTwoTypeFamily κ) := fun j => twoBlockList m m' D i (ii.succAbove j) with hL'
  set τ : Equiv.Perm (Fin (D + 1)) := (finSuccEquiv' (Fin.last D)).trans (finSuccEquiv' ii).symm with hτ
  have hτ_last : τ (Fin.last D) = ii := by
    simp [hτ, finSuccEquiv'_at]
  have hτ_cs : ∀ j : Fin D, τ j.castSucc = ii.succAbove j := fun j => by
    simp [hτ, finSuccEquiv'_below (Fin.castSucc_lt_last j)]
  have hl1 : twoBlockList m m' D i ∘ τ = Fin.snoc L' (blockLine m' 1) := by
    funext k
    induction k using Fin.lastCases with
    | last => simp [hτ_last, twoBlockList, hii]
    | cast j => simp [hτ_cs, hL']
  have hl0 : twoBlockList m m' D (i + 1) ∘ τ = Fin.snoc L' (blockLine m 0) := by
    funext k
    induction k using Fin.lastCases with
    | last => simp [hτ_last, twoBlockList, hii]
    | cast j =>
      simp only [Function.comp_apply, hτ_cs, Fin.snoc_castSucc, hL', twoBlockList]
      unfold Fin.succAbove
      split_ifs <;> simp_all [Fin.lt_def] <;> omega
  have hsm : ∀ i' j, IsSmoothHerm (twoBlockList m m' D i' j) := fun i' j => by
    unfold twoBlockList
    split_ifs
    · exact isSmoothHerm_blockLine hm 0
    · exact isSmoothHerm_blockLine hms' 1
  have hL's : ∀ j, IsSmoothHerm (L' j) := fun j => hsm i _
  have hfam := hI (Fin 2) (FinTwoTypeFamily κ)

  have e1 : I (Fin 2) (FinTwoTypeFamily κ) (twoBlockIdeal x (matAct B x)) (D + 1) (twoBlockList m m' D i) =
      recR (I (Fin 2) (FinTwoTypeFamily κ)) (twoBlockIdeal x (matAct B x)) L' (blockLine m' 1) (twoBlockNum l) := by
    rw [← hfam.1 _ _ _ τ hP (hsm i), hl1]
    exact hfam.2.2 _ D L' _ _ (Pi.single 1 1) hP hL's (isSmoothHerm_blockLine hms' 1)
      (fun k => by fin_cases k <;> simp [blockLine]) (isMultiHomog_twoBlockNum l) (twoBlockNum_not_mem hl hxc)
  have e0 : I (Fin 2) (FinTwoTypeFamily κ) (twoBlockIdeal x (matAct B x)) (D + 1) (twoBlockList m m' D (i + 1)) =
      recR (I (Fin 2) (FinTwoTypeFamily κ)) (twoBlockIdeal x (matAct B x)) L' (blockLine m 0) (twoBlockDen c) := by
    rw [← hfam.1 _ _ _ τ hP (hsm (i + 1)), hl0]
    exact hfam.2.2 _ D L' _ _ (Pi.single 0 1) hP hL's (isSmoothHerm_blockLine hm 0)
      (fun k => by fin_cases k <;> simp [blockLine]) (isMultiHomog_X_blk 0 c) (twoBlockDen_not_mem hxc)
  have hdeg : (fun j => (L' j).a) = twoBlockDegList D i := by
    funext j
    rw [twoBlockDegList_eq m m' D i j, hL']
    congr 2

  have hint : arInt (twoBlockIdeal x (matAct B x)) (twoBlockNum l) (blockLine m' 1) L' =
      arInt (twoBlockIdeal x (matAct B x)) (twoBlockDen c) (blockLine m 0) L' :=
    GroundTheory.Heights₂.Heights.Inter.DiagRAux.ptsIntegral_congr_mcPts _ (fun _ _ _ => rfl)
      fun z hz => logNorm_eq hB hm' hl hz
  have hhor := horiz_eq hH hsp hl (fun W => I (Fin 2) (FinTwoTypeFamily κ) W D L')
  unfold twoBlockCoeff twoBlockVert
  rw [e1, e0, ReciprocityTheory.ChartRestriction.G.AI.I2.recR_eq, ReciprocityTheory.ChartRestriction.G.AI.I2.recR_eq, cycR_split, cycR_split, hint, hhor,
    vertR_eq_vertCycleNum, vertR_eq_vertCycleNum, hdeg]
  ring
end TwoBlockCoeffCycle
end GroundTheory.Heights₂.Heights.HilbertSamuel
