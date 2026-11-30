-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArith_proof_53aa4a9fa8d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:23:33.201129+00:00
-- url     : https://prove2.me/submissions/e2b641e8-1416-4f3c-ad2f-2905bc002cf8

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_1b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageArith
import Theorems.hex_fd.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_ringKrullDim_eq_26d15bdbfd5e
import Theorems.hex_22.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_div_mem_of_sum_5fe3a15eb471
import Theorems.hex_95.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_ratio_mem_of_sum_229df41438e7
import Theorems.hex_6e.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mem_db8d7a122df7
import Theorems.hex_f0.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_isMultiHomog_X_single_b35ceeacd640
import Theorems.hex_9e.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mul_pow_of_block_05a8a2393498
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_22.hex_73.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_horizontal_871a820b28bd
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_bf.hex_95.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_relevant_99031b883ef8
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open BlockImageArithmetic
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace BlockImageArith
theorem _root_.solution : BlockImageArith.Statement := by
  intro D K _ _ ι _ Ω _ _ y k₀ r M N x hY hbir hB _
  classical
  obtain ⟨hK, ⟨_, _, hrel⟩, _, hdim⟩ := hY
  have hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := by
    intro k
    obtain ⟨i, hi⟩ := hrel k
    refine ⟨i, fun h0 ↦ hi ?_⟩
    show mConeMap y (X ⟨k, i⟩) = 0
    simp [mConeMap, h0]
  choose c hc using hnz
  obtain ⟨j₀, hj₀⟩ : ∃ j, x j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hc k₀
    rw [hB.2 (c k₀)]
    simp [h]
  let c' : ∀ k, GlobalTheory (Fin r) k := fun _ ↦ j₀.2
  have hc' : ∀ k, x ⟨k, c' k⟩ ≠ 0 := fun _ ↦ hj₀
  set Fy := CoordinateConeArithVar.ratioField y c with hFy
  set Fx := CoordinateConeArithVar.ratioField (ι := GlobalTheory (Fin r)) x c' with hFx
  have hxF : ∀ j, x j / x j₀ ∈ Fx := fun j ↦ IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have hLx : Fx ≤ Fy := by
    rw [hFx, IntermediateField.adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    exact ratio_mem_of_sum Fy x (fun i ↦ y ⟨k₀, i⟩) M hB.1 (c k₀) (hc k₀)
      (fun i ↦ IntermediateField.subset_adjoin _ _ ⟨⟨k₀, i⟩, rfl⟩) p ⟨p.1, c' p.1⟩
  have hLy : Fy ≤ Fx := by
    rw [hFy, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨k, i⟩, rfl⟩
    show y ⟨k, i⟩ / y ⟨k, c k⟩ ∈ Fx
    have hyF : ∀ i, y ⟨k₀, i⟩ / x j₀ ∈ Fx := fun i ↦
      div_mem_of_sum Fx (fun i ↦ y ⟨k₀, i⟩) x N hB.2 j₀ hxF i
    let w : (Σ k, ι k) → Ω := fun p ↦ if p.1 = k₀ then y p / x j₀ else 0
    have hwF : ∀ p, w p ∈ Fx := by
      rintro ⟨k', i'⟩
      by_cases h : k' = k₀
      · subst h
        simp only [w, if_true]
        exact hyF i'
      · simp only [w, h, if_false]
        exact zero_mem _
    have hw : ∀ i, w ⟨k₀, i⟩ * x j₀ = y ⟨k₀, i⟩ := fun i ↦ by
      simp only [w, if_true]
      exact div_mul_cancel₀ _ hj₀
    obtain ⟨n, g', h', hg', hh', hh0, heq⟩ := hbir _ (X ⟨k, i⟩) (X ⟨k, c k⟩)
      (isMultiHomog_X_single ⟨k, i⟩) (isMultiHomog_X_single ⟨k, c k⟩)
      (by rw [aeval_X]; exact hc k)
    rw [aeval_X, aeval_X] at heq
    have hd : ∀ k', k' ≠ k₀ → blockDeg k₀ n k' = 0 := fun k' hk' ↦ by simp [blockDeg, hk']
    have e1 := aeval_mul_pow_of_block y w k₀ (x j₀) hw hg' hd
    have e2 := aeval_mul_pow_of_block y w k₀ (x j₀) hw hh' hd
    have hwh : aeval w h' ≠ 0 := fun h0 ↦ hh0 (by rw [← e2, h0, zero_mul])
    have hrat : y ⟨k, i⟩ / y ⟨k, c k⟩ = aeval w g' / aeval w h' := by
      rw [div_eq_div_iff (hc k) hwh]
      apply mul_right_cancel₀ (pow_ne_zero (blockDeg k₀ n k₀) hj₀)
      linear_combination heq + y ⟨k, i⟩ * e2 - y ⟨k, c k⟩ * e1
    rw [hrat]
    exact div_mem (aeval_mem Fx w hwF g') (aeval_mem Fx w hwF h')
  have hLeq : Fy = Fx := le_antisymm hLy hLx
  have hdy := ringKrullDim_eq y c hc
  rw [hdim] at hdy
  rw [coordIdeal_eq_mCoordIdeal]
  refine ⟨⟨()⟩, ⟨RingHom.ker_isPrime _, CoordinateConeArithVar.isMultiHomogIdeal x,
    CoordinateConeArithVar.relevant x c' hc'⟩, CoordinateConeArithVar.horizontal x, ?_⟩
  rw [ringKrullDim_eq x c' hc']
  rw [← hFy, hLeq] at hdy
  generalize (Algebra.trdeg ℤ Fx).toENat = t at hdy ⊢
  have h1 : ((D + 1 + Fintype.card K : ℕ) : ℕ∞) = t + Fintype.card K + 1 := by exact_mod_cast hdy
  induction t using ENat.recTopCoe with
  | top => simp at h1
  | coe t =>
    have h2 : D + 1 + Fintype.card K = t + Fintype.card K + 1 := by exact_mod_cast h1
    have h3 : t = D := by omega
    subst h3
    rw [Fintype.card_unit]
    norm_cast
end BlockImageArith
end GroundTheory.Heights₂.Heights.HilbertSamuel
