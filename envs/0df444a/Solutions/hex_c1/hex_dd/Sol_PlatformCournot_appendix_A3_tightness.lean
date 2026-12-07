-- Prove2me | solution 1 for PlatformCournot.appendix_A3_tightness
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:06:10.70854+00:00
-- url     : https://prove2.me/submissions/45be91dd-bacd-4d0a-9df4-ea81d159c139

import Mathlib
import Definitions.hex_94.hex_77.Def_PlatformCournot_Assumption1
import Definitions.hex_95.hex_ac.Def_PlatformCournot_IsNash
import Definitions.hex_13.hex_ff.Def_PlatformCournot_poa
import Definitions.hex_eb.hex_54.Def_PlatformCournot_poaBound
import Definitions.hex_e7.hex_d0.Def_PlatformCournot_linearCost
import Definitions.hex_87.hex_06.Def_PlatformCournot_worstSlope
import Theorems.hex_a6.hex_f6.Thm_PlatformCournot_lemma_1
import Theorems.hex_f1.hex_41.Thm_PlatformCournot_appendix_A3_efficient_welfare
import Theorems.hex_55.hex_98.Thm_PlatformCournot_appendix_A3_single_market
import Theorems.hex_0b.hex_c5.Thm_PlatformCournot_appendix_A3_decoupling

open PlatformCournot
open scoped ENNReal

private lemma assumption1_linearCost_tight {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    Assumption1 (fun i => linearCost (c i)) := by
  intro i
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold linearCost
    exact ((LinearMap.mulLeft ℝ (c i)).convexOn convex_univ).sup (convexOn_const 0 convex_univ)
  · intro x hx
    have heq : ∀ᶠ y in nhds x, linearCost (c i) y = c i * y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      unfold linearCost
      exact max_eq_left (mul_nonneg (hc i) (le_of_lt hy))
    exact ((differentiableAt_id.const_mul (c i)).congr_of_eventuallyEq heq).differentiableWithinAt
  · intro x hx
    unfold linearCost
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hc i) hx)
  · intro x
    unfold linearCost
    exact le_max_right _ _

theorem solution {n m : ℕ} (D : AffineDemand m) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (a : ℝ) (ha : ∀ j, D.α j = a) (c₁ : ℝ) (hc₁ : 0 ≤ c₁) (hlt : c₁ < a) :
    Assumption1 (fun i => linearCost (worstSlope n a c₁ i)) ∧
      (∃ q, IsNash D (fun i => linearCost (worstSlope n a c₁ i)) Set.univ q) ∧
      ∀ q, IsNash D (fun i => linearCost (worstSlope n a c₁ i)) Set.univ q →
        poa D (fun i => linearCost (worstSlope n a c₁ i)) q = ENNReal.ofReal (poaBound n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c : Fin n → ℝ := worstSlope n a c₁
  have h3n5 : (0 : ℝ) < 3 * (n : ℝ) + 5 := by positivity
  have hc_ge_c1 : ∀ i, c₁ ≤ c i := by
    intro i
    unfold c worstSlope
    split_ifs
    · exact le_refl c₁
    · have h1 : (2 * (n : ℝ) + 3) / (3 * (n : ℝ) + 5) ≤ 1 := by
        rw [div_le_one h3n5]; linarith
      nlinarith
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i => le_trans hc₁ (hc_ge_c1 i)
  have hc_inf : (⨅ i, c i) = c₁ := by
    apply le_antisymm
    · have hle := ciInf_le (Set.finite_range c).bddBelow (⟨0, hn⟩ : Fin n)
      have h0 : c ⟨0, hn⟩ = c₁ := by simp [c, worstSlope]
      rwa [h0] at hle
    · exact le_ciInf hc_ge_c1
  have hassump : Assumption1 (fun i => linearCost (c i)) := assumption1_linearCost_tight c hc_nonneg
  have hex : ∃ q, IsNash D (fun i => linearCost (c i)) Set.univ q := by
    obtain ⟨⟨q, hq, _⟩, _⟩ := lemma_1 D (fun i => linearCost (c i)) hassump Set.univ
    exact ⟨q, hq⟩
  refine ⟨hassump, hex, fun q hq => ?_⟩
  have heff : efficientWelfare D (fun i => linearCost (c i)) Set.univ =
      ∑ j, (a - c₁) ^ 2 / (2 * D.β j) := by
    rw [appendix_A3_efficient_welfare D hn c hc_nonneg, hc_inf]
    apply Finset.sum_congr rfl
    intro j _
    rw [ha j, max_eq_left (by linarith)]
  have hqj_ex : ∀ j : Fin m, ∃ qj,
      IsNash D (fun i => linearCost (c i)) (Set.univ ×ˢ {j}) qj ∧
      socialWelfare D (fun i => linearCost (c i)) qj =
        ((n : ℝ) + 2) * (a - c₁) ^ 2 / ((3 * (n : ℝ) + 5) * D.β j) := by
    intro j
    have hsm := (appendix_A3_single_market D hn j).2 c₁ hc₁ (by rw [ha j]; exact hlt)
    rw [ha j] at hsm
    obtain ⟨⟨qj, hqj_nash⟩, hqj_sw⟩ := hsm
    exact ⟨qj, hqj_nash, hqj_sw qj hqj_nash⟩
  choose qj hqj_nash hqj_sw using hqj_ex
  have hsw : socialWelfare D (fun i => linearCost (c i)) q =
      (2 * ((n : ℝ) + 2) / (3 * (n : ℝ) + 5)) * ∑ j, (a - c₁) ^ 2 / (2 * D.β j) := by
    rw [appendix_A3_decoupling D c hc_nonneg q hq qj hqj_nash]
    simp_rw [hqj_sw]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hb : D.β j ≠ 0 := ne_of_gt (D.β_pos j)
    have h3n5ne : 3 * (n : ℝ) + 5 ≠ 0 := ne_of_gt h3n5
    field_simp
  set W := ∑ j, (a - c₁) ^ 2 / (2 * D.β j)
  have hW_pos : 0 < W := by
    let j₀ : Fin m := ⟨0, hm⟩
    have hterm_pos : 0 < (a - c₁) ^ 2 / (2 * D.β j₀) :=
      div_pos (sq_pos_of_pos (by linarith)) (by linarith [D.β_pos j₀])
    have hle : (a - c₁) ^ 2 / (2 * D.β j₀) ≤ W :=
      Finset.single_le_sum (f := fun j => (a - c₁) ^ 2 / (2 * D.β j))
        (fun j _ => div_nonneg (sq_nonneg _) (by linarith [D.β_pos j]))
        (Finset.mem_univ j₀)
    linarith
  have hfac_pos : 0 < 2 * ((n : ℝ) + 2) / (3 * (n : ℝ) + 5) := by positivity
  have hsw_pos : 0 < 2 * ((n : ℝ) + 2) / (3 * (n : ℝ) + 5) * W := mul_pos hfac_pos hW_pos
  unfold poa
  rw [heff, hsw]
  rw [if_neg (by intro h; linarith [h.1])]
  rw [← ENNReal.ofReal_div_of_pos hsw_pos]
  congr 1
  unfold poaBound
  have hWne : W ≠ 0 := ne_of_gt hW_pos
  have h3n5ne : 3 * (n : ℝ) + 5 ≠ 0 := ne_of_gt h3n5
  have hn2ne : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3n6ne : 3 * (n : ℝ) + 6 ≠ 0 := by positivity
  field_simp
  ring
