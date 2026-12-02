-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_proof_f9b135865e74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:25:14.058874+00:00
-- url     : https://prove2.me/submissions/19a0c3fa-670d-4243-8363-78f312b32eba

import Mathlib
import Definitions.hex_12.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockModuleFinite
import Definitions.hex_b4.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCycleExpand
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_cf.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsHomogeneousGrL
import Definitions.hex_1c.hex_40.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_TwoLeKrullDimOfRelevantPrime
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_3a.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockModuleFinite
import Theorems.hex_56.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_cone_X_95e22cd5bc4e
import Theorems.hex_ad.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_cone_num_65b1f07e578f
import Theorems.hex_e5.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_coneMap_firstBlock_linearForm_060559085041
import Theorems.hex_e4.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_mem_twoBlockIdeal_518fde1ad9e7
import Theorems.hex_76.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_le_of_add_one_le__81c3f4a099b5
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_d9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_isMultiHomog_X_410350c0267f
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_8e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_proof_0b345c655c4f
import Theorems.hex_4d.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedNumberPolynomial_proof_ede43e0d059c
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_5a.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCycleExpand_isMultiHomog_twoBlockDen_c684712665fe
import Theorems.hex_c9.hex_62.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCycleExpand_isMultiHomog_twoBlockNum_b6f20121969c
import Theorems.hex_89.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCycleExpand_proof_e5f31facf4d1
import Theorems.hex_fd.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_proof_3b527992a4a0
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_88.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumPoint_proof_19b16af12153
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
import Theorems.hex_bb.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_krullDim_quotient_add_one_le
import Theorems.hex_c0.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_X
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
open TwoBlockModuleFinite
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace TwoBlockModuleFinite
theorem _root_.solution : TwoBlockModuleFinite.Statement := by
  classical
  have hA := CoordArithOfFnField.proof
  have hF := TwoBlockFnField.proof
  intro D Ω _ _ κ _ x B c l hx hli hB hspan hxc
  obtain ⟨hFp, -⟩ := hF Ω κ x B hB
  set x' := matAct B x with hx'def
  have hxA : IsArithVar (mCoordIdeal (ι := GlobalTheory κ) x) (D + 1) := by
    rw [← coordIdeal_eq_mCoordIdeal]
    exact hx
  have hxc0 : x ⟨(), c⟩ ≠ 0 := hli.ne_zero _
  have hx'0 : ∃ j, x' ⟨(), j⟩ ≠ 0 := by
    by_contra h
    push Not at h
    apply hxc0
    rw [hxc]
    exact Finset.sum_eq_zero fun j _ => by
      obtain ⟨⟨⟩, j⟩ := j
      rw [h j, mul_zero]
  obtain ⟨i₁, hi₁⟩ := hx'0
  have hpA : IsArithVar (twoBlockIdeal x x') (D + 1) :=
    hA Unit (GlobalTheory κ) (Fin 2) (FinTwoTypeFamily κ) Ω x (pair x x') (D + 1) ⟨0⟩
      (fun k => by
        fin_cases k
        · exact ⟨c, by simpa [pair] using hxc0⟩
        · exact ⟨i₁, by simpa [pair] using hi₁⟩) hFp.symm hxA
  obtain ⟨S, hS, hPS⟩ := hpA.2.1.2.1

  have hL : ∀ i : κ, ∃ L : Ix κ → ℤ, x ⟨(), i⟩ = ∑ j, (L j : Ω) * x' j := by
    intro i
    have hmem : x ⟨(), i⟩ ∈ Submodule.span ℤ (Set.range x') := hspan (Submodule.subset_span ⟨_, rfl⟩)
    obtain ⟨L, hL⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    exact ⟨L, by rw [← hL]; simp [zsmul_eq_mul]⟩
  choose L hL using hL

  set N : ℕ := ∏ p : Ix κ × Ix κ, (B p.1 p.2).den with hN
  have hN0 : 0 < N := Finset.prod_pos fun p _ => (B p.1 p.2).den_pos
  have hn : ∀ j i, ∃ z : ℤ, (z : ℚ) = N * B j i := by
    intro j i
    obtain ⟨M, hM⟩ : (B j i).den ∣ N :=
      Finset.dvd_prod_of_mem (fun p : Ix κ × Ix κ => (B p.1 p.2).den) (Finset.mem_univ (j, i))
    refine ⟨M * (B j i).num, ?_⟩
    rw [hM]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose n hn using hn
  have hNx' : ∀ j : κ, (N : Ω) * x' ⟨(), j⟩ = ∑ i, (n ⟨(), j⟩ i : Ω) * x i := by
    intro j
    simp only [hx'def, matAct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    congr 1
    have h := congrArg (fun q : ℚ => (q : Ω)) (hn ⟨(), j⟩ i)
    push_cast at h
    rw [h]
  have hPO : twoBlockIdeal x x' ≤ twoBlockMOuter x x' c := le_sup_left
  have hPI : twoBlockIdeal x x' ≤ twoBlockMInner x x' l := le_sup_left
  have hgO : ∀ j : κ, twoBlockDen c * X ⟨1, j⟩ ∈ twoBlockMOuter x x' c := fun j =>
    Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  have hgI : ∀ i : κ, twoBlockNum l * X ⟨0, i⟩ ∈ twoBlockMInner x x' l := fun i =>
    Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  have hlx : ∑ j, (l j : Ω) * x' j = x ⟨(), c⟩ := hxc.symm
  refine ⟨?_, ?_, ?_, ⟨N, hN0, ?_⟩, ?_⟩
  ·
    refine ⟨S ∪ Set.range fun j : κ => twoBlockDen c * X ⟨1, j⟩, ?_, ?_⟩
    · rintro f (hf | ⟨j, rfl⟩)
      · exact hS f hf
      · exact ⟨_, ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul (TwoBlockCycleExpand.isMultiHomog_twoBlockDen c)
          (ReciprocityTheory.ChartRestriction.G.Geo.isMultiHomog_X _)⟩
    · rw [twoBlockMOuter, hPS, Ideal.span_union]
  ·
    refine ⟨S ∪ Set.range fun i : κ => twoBlockNum l * X ⟨0, i⟩, ?_, ?_⟩
    · rintro f (hf | ⟨i, rfl⟩)
      · exact hS f hf
      · exact ⟨_, ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul (TwoBlockCycleExpand.isMultiHomog_twoBlockNum l)
          (ReciprocityTheory.ChartRestriction.G.Geo.isMultiHomog_X _)⟩
    · rw [twoBlockMInner, hPS, Ideal.span_union]
  ·
    rw [twoBlockMInner, sup_le_iff]
    refine ⟨hPO, Ideal.span_le.mpr ?_⟩
    rintro _ ⟨i, rfl⟩
    have hd : twoBlockNum l * X ⟨0, i⟩ - twoBlockDen c * twoBlockNum (L i) ∈ twoBlockIdeal x x' := by
      rw [mem_twoBlockIdeal, map_sub, map_mul, map_mul, cone_num, cone_num, twoBlockDen, cone_X, cone_X, hlx,
        ← hL i]
      simp [pair]
      ring
    have hs : twoBlockDen c * twoBlockNum (L i) ∈ twoBlockMOuter x x' c := by
      rw [twoBlockNum, Finset.mul_sum]
      exact Ideal.sum_mem _ fun j _ => by
        rw [mul_left_comm]
        exact Ideal.mul_mem_left _ _ (hgO j.2)
    have h := Ideal.add_mem _ (hPO hd) hs
    rwa [sub_add_cancel] at h
  ·
    intro f hf
    rw [twoBlockMOuter, Submodule.mem_sup] at hf
    obtain ⟨p, hp, s, hs, rfl⟩ := hf
    rw [mul_add]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hPI hp)) ?_
    induction hs using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      have hd : (N : MRing (FinTwoTypeFamily κ)) * (twoBlockDen c * X ⟨1, j⟩) -
          twoBlockNum l * ∑ i : Ix κ, MvPolynomial.C (n ⟨(), j⟩ i) * (X ⟨0, i.2⟩ : MRing (FinTwoTypeFamily κ)) ∈
            twoBlockIdeal x x' := by
        rw [mem_twoBlockIdeal, map_sub, map_mul, map_mul, map_mul, map_natCast, cone_num, coneMap_firstBlock_linearForm, twoBlockDen, cone_X,
          cone_X, hlx, ← hNx' j]
        simp [pair]
        ring
      have hs : twoBlockNum l * ∑ i : Ix κ, MvPolynomial.C (n ⟨(), j⟩ i) * (X ⟨0, i.2⟩ : MRing (FinTwoTypeFamily κ)) ∈
          twoBlockMInner x x' l := by
        rw [Finset.mul_sum]
        exact Ideal.sum_mem _ fun i _ => by
          rw [mul_left_comm]
          exact Ideal.mul_mem_left _ _ (hgI i.2)
      have h := Ideal.add_mem _ (hPI hd) hs
      rwa [sub_add_cancel] at h
    | zero => simp
    | add a b _ _ ha hb =>
      rw [mul_add]
      exact Ideal.add_mem _ ha hb
    | smul r a _ ha =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ _ ha
  ·
    intro W hW hIW _
    have : (twoBlockIdeal x x').IsPrime := hpA.2.1.1
    have := hW
    have hlt : twoBlockIdeal x x' < W := by
      refine lt_of_le_of_ne (hPI.trans hIW) fun h => ?_
      have hm : twoBlockNum l * X ⟨0, c⟩ ∈ twoBlockIdeal x x' := by
        rw [h]
        exact hIW (hgI c)
      rw [mem_twoBlockIdeal, map_mul, cone_num, cone_X, hlx] at hm
      simp [pair, hxc0] at hm
    have h := krullDim_quotient_add_one_le hlt
    rw [hpA.2.2.2, Fintype.card_fin, show D + 1 + 2 = D + 2 + 1 by omega] at h
    rw [Fintype.card_fin]
    exact le_of_add_one_le' h
end TwoBlockModuleFinite
end GroundTheory.Heights₂.Heights.HilbertSamuel
