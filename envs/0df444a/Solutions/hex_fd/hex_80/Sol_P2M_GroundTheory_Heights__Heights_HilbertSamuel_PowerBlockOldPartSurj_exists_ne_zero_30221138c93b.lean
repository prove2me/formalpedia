-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_ne_zero_30221138c93b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:49:52.014059+00:00
-- url     : https://prove2.me/submissions/56f537d7-1357-477a-a059-3789f8599ad0

import Mathlib
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockOldPartSurj
import Theorems.hex_15.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_congr_68897805f07c
import Theorems.hex_0f.hex_56.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_sub_7d1c75c791b3
import Theorems.hex_05.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_sum_ff80590d2384
import Theorems.hex_e1.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_mul_e3acc2eece9e
import Theorems.hex_89.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_chartMon_3636f4b528ba
import Theorems.hex_6e.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_aeval_chartMon_0dc921fbeb2d
import Theorems.hex_74.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_eval_chartMon_d7f108356e55
import Theorems.hex_2a.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_mem_of_homog_fa3aa7d1e221
import Theorems.hex_f6.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_form_of_mem_chartRingZ_2814b9cd67ab
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {a : K → ℤ} {m N : ℕ}
    {v : Fin N → Ω} (hgen : KH.GeneratesOn y (fun k => (m : ℤ) * a k) v) {L E : K → ℕ} {G : Fin N → MRing ι}
    (hG : ∀ j, IsMultiHomog (G j) E) (hE : ∀ k, (E k : ℤ) = m * a k + L k)
    (hGy : ∀ j, aeval y (G j) = v j * ∏ k, y ⟨k, c k⟩ ^ L k)
    {x : (Σ k, ι k) → ℂ} (hx : x ∈ mcPts (mCoordIdeal y)) (hxc : ∀ k, x ⟨k, c k⟩ ≠ 0) :
    ∃ j, eval x (map (Int.castRingHom ℂ) (G j)) ≠ 0 := by
  obtain ⟨u, hu, hsum⟩ := hgen c hc
  have hsum' : ∑ j, u j * (v j * ∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * a k))) = 1 := hsum
  choose ε U hU hUv using fun j => exists_form_of_mem_chartRingZ y c hc (hu j)
  have hle : ∀ j k, ε j k ≤ ∑ i, ε i k := fun j k =>
    Finset.single_le_sum (f := fun i => ε i k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  set Dt : K → ℕ := fun k => ∑ i, ε i k with hDt
  set Φ : MRing ι := ∑ j, U j * G j * chartMon c (fun k => Dt k - ε j k) - chartMon c (fun k => Dt k + E k)
    with hΦ
  have hΦh : IsMultiHomog Φ (fun k => Dt k + E k) :=
    homog_sub (homog_sum _ fun j _ => homog_congr (homog_mul (homog_mul (hU j) (hG j)) (homog_chartMon c _))
      fun k => by
        have := hle j k
        simp only [Pi.add_apply, hDt] at this ⊢
        omega) (homog_chartMon c _)
  have key : ∀ j, (∏ k, y ⟨k, c k⟩ ^ ε j k) * (∏ k, y ⟨k, c k⟩ ^ L k) * (∏ k, y ⟨k, c k⟩ ^ (Dt k - ε j k)) =
      (∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * a k))) * ∏ k, y ⟨k, c k⟩ ^ (Dt k + E k) := by
    intro j
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [← zpow_natCast, ← zpow_add₀ (hc k)]
    congr 1
    have h1 := hE k
    have h2 : ε j k ≤ Dt k := hle j k
    push_cast [Nat.cast_sub h2]
    linarith
  have hΦy : aeval y Φ = 0 := by
    rw [hΦ, map_sub, map_sum, aeval_chartMon, sub_eq_zero]
    calc ∑ j, aeval y (U j * G j * chartMon c (fun k => Dt k - ε j k))
        = ∑ j, u j * (v j * ∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * a k))) * ∏ k, y ⟨k, c k⟩ ^ (Dt k + E k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, hUv j, hGy j, aeval_chartMon]
          calc (u j * ∏ k, y ⟨k, c k⟩ ^ ε j k) * (v j * ∏ k, y ⟨k, c k⟩ ^ L k) *
                ∏ k, y ⟨k, c k⟩ ^ (Dt k - ε j k)
              = u j * v j * ((∏ k, y ⟨k, c k⟩ ^ ε j k) * (∏ k, y ⟨k, c k⟩ ^ L k) *
                  ∏ k, y ⟨k, c k⟩ ^ (Dt k - ε j k)) := by ring
            _ = _ := by rw [key j]; ring
      _ = ∏ k, y ⟨k, c k⟩ ^ (Dt k + E k) := by rw [← Finset.sum_mul, hsum', one_mul]
  have hΦx := hx.2 Φ (mem_of_homog hΦh hΦy)
  by_contra hall
  simp only [not_exists, not_not] at hall
  simp only [hΦ, map_sub, map_sum, map_mul, eval_chartMon, hall, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_sub, neg_eq_zero] at hΦx
  exact (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hxc k)) hΦx
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
