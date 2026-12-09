-- Prove2me | solution 1 for Noba2021.Bridges.discountedBarrierDenominator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:18:38.939339+00:00
-- url     : https://prove2.me/submissions/b16d9668-5854-4f8e-86e9-42bd0d9cd4be

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) :
    0 ≤ nu M q a ∧ nu M q a < 1 ∧
    (∀ x, 0 ≤ nuX M q x a ∧ nuX M q x a ≤ 1) ∧
    0 < 1-nu M q a*nuX M q 0 a := by
  obtain ⟨D,hDm,hDc,_,hDa⟩ := Noba2021.Bridges.drawdownRegularVersion M
  let G (ω : Ω) := disc q (firstAbove D a ω)
  have he : nu M q a = ∫ ω, G ω ∂P := by
    apply integral_congr_ae
    filter_upwards [hDa] with ω ho
    change disc q (firstBelow (upper M a a) 0 ω) = disc q (firstAbove D a ω)
    congr 1
    unfold firstBelow firstAbove
    congr 1
    ext t
    simp only [mem_setOf_eq,upper,sub_self,← ho,sub_neg]
  have hC := Noba2021.Bridges.discountContinuous q hq
  have hm : Measurable G := hC.measurable.comp
    (Noba2021.Bridges.strictPositivePassageMeasurable D a hDm hDc)
  have hQ := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
  have hb (ω : Ω) : ‖G ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hQ _).1]
    exact (hQ _).2
  have hI : Integrable G P :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  have hN : 0 ≤ nu M q a := by rw [he]; exact integral_nonneg (fun _ => (hQ _).1)
  have hp : ∀ᵐ ω ∂P, 0 < 1-G ω := by
    filter_upwards [hDa] with ω ho
    have hD₀ : D 0 ω = 0 := by
      rw [ho,Kyprianou.Ch03.reflectedSup,M.levy.start_zero]
      have hR : LevyExtrema.SBA.runSup (fun s => M.X s ω) 0 = M.X 0 ω := by
        unfold LevyExtrema.SBA.runSup
        rw [Icc_self,image_singleton,csSup_singleton]
      simp only [hR,M.levy.start_zero,max_self,sub_zero]
    have hn : firstAbove D a ω ≠ 0 := fun hh =>
      ha.not_ge (hD₀ ▸ (Noba2021.Bridges.strictPassageContact D ω a (hDc ω)).2 0 hh)
    let T := firstAbove D a ω
    change 0 < 1-disc q T
    cases hT : T with
    | top => simpa [disc]
    | coe t =>
      have ht : 0 < t := by
        by_contra! h
        have he : t = 0 := le_antisymm h bot_le
        apply hn
        change T = 0
        rw [hT,he]
        rfl
      have hr : 0 < (t:ℝ) := by exact_mod_cast ht
      rw [disc,if_neg WithTop.coe_ne_top,WithTop.untopD_coe]
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hq) hr))
  have hs : P (Function.support (fun ω => 1-G ω)) ≠ 0 := by
    intro hz
    have hh := measure_eq_zero_iff_ae_notMem.mp hz
    have he := (hh.and hp).exists
    obtain ⟨ω,h₁,h₂⟩ := he
    exact h₁ (ne_of_gt h₂)
  have hLess : nu M q a < 1 := by
    have hh := (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hw => hw.le)
      ((integrable_const (1:ℝ)).sub hI)).mpr (by exact bot_lt_iff_ne_bot.mpr hs)
    change 0 < ∫ ω, 1-G ω ∂P at hh
    rw [integral_sub (integrable_const _) hI,integral_const,probReal_univ,one_smul,← he] at hh
    exact sub_pos.mp hh
  have hx (x : ℝ) : 0 ≤ nuX M q x a ∧ nuX M q x a ≤ 1 := by
    unfold nuX
    have H := norm_integral_le_of_norm_le_const (μ:=P)
      (f:=fun ω => disc q (firstAbove (lower M x) a ω)) (C:=1)
      (Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hQ _).1]
        exact (hQ _).2))
    exact ⟨integral_nonneg (fun _ => (hQ _).1), (Real.le_norm_self _).trans (by simpa only [probReal_univ,mul_one] using H)⟩
  refine ⟨hN,hLess,hx,sub_pos.mpr ?_⟩
  calc
    _ ≤ nu M q a * 1 := mul_le_mul_of_nonneg_left (hx 0).2 hN
    _ < 1 := by rwa [mul_one]
