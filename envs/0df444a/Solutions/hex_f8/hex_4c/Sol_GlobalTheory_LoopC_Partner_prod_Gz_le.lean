-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.prod_Gz_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:14:00.890724+00:00
-- url     : https://prove2.me/submissions/b3d02cb3-0520-416a-8714-d63202c76713

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
import Theorems.hex_02.hex_fc.Thm_GlobalTheory_LoopC_Partner_one_le_prod_real
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution {b C B T T' : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (hr : 1 ≤ D.R.rS) (hT : 1 ≤ T * T') (hB : T * T' ≤ B)
    (Z : GramM D) :
    ∏ τ, Gz D T T' Z τ ≤ (B * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2) ^ D.R.f * sizeZ D b C Z ^ 2 := by
  obtain ⟨hcard, -, -, -, hrd, -⟩ := GlobalTheory.real_places_facts D
  have hH : 0 < b ^ (C * (D.R.m : ℝ) ^ 2) := Real.rpow_pos_of_pos (by linarith) _
  have hB1 : 1 ≤ B := hT.trans hB
  have hnn : ∀ l τ, 0 ≤ absDl D Z l τ := fun l τ => by
    unfold absDl absReal
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hM1 : ∀ l τ, 1 ≤ max 1 (absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2)) := fun l τ => le_max_left _ _
  have hsq : ∀ l τ, absDl D Z l τ ^ 2 ≤
      (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2 * max 1 (absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2 := fun l τ => by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (hnn l τ) ?_ 2
    have h := le_max_right 1 (absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2))
    rw [div_le_iff₀ hH] at h
    linarith
  have hpt : ∀ τ, |Gz D T T' Z τ| ≤ B * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2 *
      (max 1 (absDl D Z (D.R.rS + 1) τ / b ^ (C * (D.R.m : ℝ) ^ 2)) *
        max 1 (absDl D Z D.R.rS τ / b ^ (C * (D.R.m : ℝ) ^ 2))) ^ 2 := fun τ => by
    unfold Gz
    have ha := hsq (D.R.rS + 1) τ
    have hc := hsq D.R.rS τ
    have hMa := one_le_pow₀ (n := 2) (hM1 (D.R.rS + 1) τ)
    have hMc := one_le_pow₀ (n := 2) (hM1 D.R.rS τ)
    have hK := sq_nonneg (b ^ (C * (D.R.m : ℝ) ^ 2))
    have hA0 := sq_nonneg (absDl D Z (D.R.rS + 1) τ)
    have hC0 := sq_nonneg (absDl D Z D.R.rS τ)
    have e1 := mul_nonneg (sub_nonneg.2 hB1) (mul_nonneg (mul_nonneg hK (zero_le_one.trans hMa)) (zero_le_one.trans hMc))
    have e2 := mul_nonneg (mul_nonneg hK (zero_le_one.trans hMa)) (sub_nonneg.2 hMc)
    have e3 := mul_nonneg (zero_le_one.trans hT) hC0
    have e4 := mul_nonneg (sub_nonneg.2 hB) hC0
    have e5 := mul_nonneg (zero_le_one.trans hB1) (sub_nonneg.2 hc)
    have e6 := mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hB1) hK) (zero_le_one.trans hMc)) (sub_nonneg.2 hMa)
    rw [abs_le]
    constructor <;> nlinarith [e1, e2, e3, e4, e5, e6, ha, hA0]
  have hprod : ∏ τ, Gz D T T' Z τ ≤ ∏ τ, (B * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2 *
      (max 1 (absDl D Z (D.R.rS + 1) τ / b ^ (C * (D.R.m : ℝ) ^ 2)) *
        max 1 (absDl D Z D.R.rS τ / b ^ (C * (D.R.m : ℝ) ^ 2))) ^ 2) :=
    calc ∏ τ, Gz D T T' Z τ ≤ |∏ τ, Gz D T T' Z τ| := le_abs_self _
      _ = ∏ τ, |Gz D T T' Z τ| := Finset.abs_prod _ _
      _ ≤ _ := Finset.prod_le_prod (fun τ _ => abs_nonneg _) (fun τ _ => hpt τ)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, Finset.prod_pow] at hprod
  have hsz : ∏ τ, (max 1 (absDl D Z (D.R.rS + 1) τ / b ^ (C * (D.R.m : ℝ) ^ 2)) *
      max 1 (absDl D Z D.R.rS τ / b ^ (C * (D.R.m : ℝ) ^ 2))) ≤ sizeZ D b C Z := by
    unfold sizeZ
    refine Finset.prod_le_prod (fun τ _ => mul_nonneg (zero_le_one.trans (hM1 _ _)) (zero_le_one.trans (hM1 _ _))) ?_
    intro τ _
    have hmem1 : D.R.rS + 1 ∈ Finset.Icc 1 (D.R.rS + 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    have hmem2 : D.R.rS ∈ (Finset.Icc 1 (D.R.rS + 1)).erase (D.R.rS + 1) :=
      Finset.mem_erase.2 ⟨by omega, Finset.mem_Icc.2 ⟨hr, by omega⟩⟩
    rw [← Finset.mul_prod_erase _ _ hmem1, ← Finset.mul_prod_erase _ _ hmem2]
    have h1 : 1 ≤ ∏ l ∈ ((Finset.Icc 1 (D.R.rS + 1)).erase (D.R.rS + 1)).erase D.R.rS,
        max 1 (absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2)) := one_le_prod_real fun l _ => hM1 l τ
    have ha := hM1 (D.R.rS + 1) τ
    have hc := hM1 D.R.rS τ
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hc)) h1
  refine hprod.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsz 2) (pow_nonneg ?_ _))
  · exact Finset.prod_nonneg fun τ _ => mul_nonneg (zero_le_one.trans (hM1 _ _)) (zero_le_one.trans (hM1 _ _))
  · exact mul_nonneg (by linarith) (sq_nonneg _)
end GlobalTheory.LoopC.Partner
