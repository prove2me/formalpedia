-- Prove2me | solution 1 for PlatformCournot.theorem_1_open_access_poa
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:04:46.263334+00:00
-- url     : https://prove2.me/submissions/bd657df3-08bf-4e7f-aa60-17cea23d8186

import Mathlib
import Definitions.hex_94.hex_77.Def_PlatformCournot_Assumption1
import Definitions.hex_95.hex_ac.Def_PlatformCournot_IsNash
import Definitions.hex_13.hex_ff.Def_PlatformCournot_poa
import Definitions.hex_eb.hex_54.Def_PlatformCournot_poaBound
import Theorems.hex_a6.hex_f6.Thm_PlatformCournot_lemma_1
import Theorems.hex_bd.hex_ce.Thm_PlatformCournot_lemma_2
import Theorems.hex_f1.hex_41.Thm_PlatformCournot_appendix_A3_efficient_welfare
import Theorems.hex_55.hex_98.Thm_PlatformCournot_appendix_A3_single_market
import Theorems.hex_0b.hex_c5.Thm_PlatformCournot_appendix_A3_decoupling
import Theorems.hex_c1.hex_dd.Thm_PlatformCournot_appendix_A3_tightness

open PlatformCournot
open scoped ENNReal

theorem solution {n m : ℕ} (D : AffineDemand m) :
    (∀ C : Fin n → ℝ → ℝ, Assumption1 C →
      (∃ q, IsNash D C Set.univ q) ∧
        ∀ q, IsNash D C Set.univ q → poa D C q ≤ ENNReal.ofReal (poaBound n)) ∧
    (1 ≤ n → 1 ≤ m → (∀ j j', D.α j = D.α j') →
      ∃ C : Fin n → ℝ → ℝ, Assumption1 C ∧ (∃ q, IsNash D C Set.univ q) ∧
        ∀ q, IsNash D C Set.univ q → poa D C q = ENNReal.ofReal (poaBound n)) := by
  have hpoa_ge1 : (1 : ℝ) ≤ poaBound n := by
    unfold poaBound
    have hpos : (0 : ℝ) < 3 * (n : ℝ) + 6 := by positivity
    have hle : 1 / (3 * (n : ℝ) + 6) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  constructor
  · intro C hC
    obtain ⟨⟨q0, hq0, _⟩, _⟩ := lemma_1 D C hC Set.univ
    refine ⟨⟨q0, hq0⟩, fun q hq => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- Case n = 0: every profile has socialWelfare = 0
      have hsw0 : ∀ p : Fin 0 → Fin m → ℝ, socialWelfare D C p = 0 := by
        intro p
        unfold socialWelfare demand
        simp
      have heff0 : efficientWelfare D C Set.univ = 0 := by
        unfold efficientWelfare
        have hne : (socialWelfare D C '' feasibleProfiles Set.univ).Nonempty := ⟨0, q, hq.1, hsw0 q⟩
        apply le_antisymm
        · apply csSup_le hne
          rintro _ ⟨p, _, rfl⟩
          rw [hsw0 p]
        · exact le_csSup ⟨0, by rintro _ ⟨p, _, rfl⟩; rw [hsw0 p]⟩ ⟨q, hq.1, hsw0 q⟩
      unfold poa
      rw [heff0, hsw0 q, if_pos ⟨rfl, rfl⟩, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hpoa_ge1
    · -- Case n >= 1
      obtain ⟨hCbar_assump, hq_bar, hpoa_le⟩ := lemma_2 D C hC q hq
      let c : Fin n → ℝ := fun i => derivWithin (C i) (Set.Ici (supply q i)) (supply q i)
      have hCbar_def : rightDerivLinearization C q = fun i => linearCost (c i) := rfl
      have hc_nonneg : ∀ i, 0 ≤ c i := by
        intro i
        by_contra hlt
        push Not at hlt
        have hzero : linearCost (c i) (-1) = 0 := (hCbar_assump i).2.2.1 (-1) (by norm_num)
        unfold linearCost at hzero
        have hpos : 0 < c i * (-1) := by linarith
        rw [max_eq_left (le_of_lt hpos)] at hzero
        linarith
      have hpoa1 : poa D C q ≤ poa D (fun i => linearCost (c i)) q := hpoa_le q hq_bar
      have hq_lin : IsNash D (fun i => linearCost (c i)) Set.univ q := hq_bar
      have heff : efficientWelfare D (fun i => linearCost (c i)) Set.univ =
          ∑ j, (max (D.α j - ⨅ i, c i) 0) ^ 2 / (2 * D.β j) :=
        appendix_A3_efficient_welfare D hn c hc_nonneg
      have hqj_ex : ∀ j : Fin m, ∃ qj,
          IsNash D (fun i => linearCost (c i)) (Set.univ ×ˢ {j}) qj := by
        intro j
        obtain ⟨⟨qj, hqj, _⟩, _⟩ := lemma_1 D (fun i => linearCost (c i)) hCbar_assump (Set.univ ×ˢ {j})
        exact ⟨qj, hqj⟩
      choose qj hqj_nash using hqj_ex
      have hsw_ge : (2 * ((n : ℝ) + 2) / (3 * (n : ℝ) + 5)) *
          ∑ j, (max (D.α j - ⨅ i, c i) 0) ^ 2 / (2 * D.β j) ≤
          socialWelfare D (fun i => linearCost (c i)) q := by
        rw [appendix_A3_decoupling D c hc_nonneg q hq_lin qj hqj_nash, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        have hsm := (appendix_A3_single_market D hn j).1 c hc_nonneg (qj j) (hqj_nash j)
        have heq : (2 * ((n : ℝ) + 2) / (3 * (n : ℝ) + 5)) *
            ((max (D.α j - ⨅ i, c i) 0) ^ 2 / (2 * D.β j)) =
            ((n : ℝ) + 2) * (max (D.α j - ⨅ i, c i) 0) ^ 2 / ((3 * (n : ℝ) + 5) * D.β j) := by
          have hb : D.β j ≠ 0 := ne_of_gt (D.β_pos j)
          have h3n5 : 3 * (n : ℝ) + 5 ≠ 0 := by positivity
          field_simp
        linarith
      set W := ∑ j, (max (D.α j - ⨅ i, c i) 0) ^ 2 / (2 * D.β j)
      set sw := socialWelfare D (fun i => linearCost (c i)) q
      have hW_nonneg : 0 ≤ W :=
        Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (by linarith [D.β_pos j]))
      have hbdd : BddAbove (socialWelfare D (fun i => linearCost (c i)) '' feasibleProfiles Set.univ) := by
        refine ⟨∑ j, D.α j ^ 2 / (2 * D.β j), ?_⟩
        rintro _ ⟨p, _, rfl⟩
        -- wait: easier, use efficientWelfare >= sw? We already know heff = W!
        unfold socialWelfare
        have hcost : 0 ≤ ∑ i, linearCost (c i) (supply p i) :=
          Finset.sum_nonneg (fun i _ => (hCbar_assump i).2.2.2 _)
        have hint : ∀ j, ∫ z in (0 : ℝ)..(demand p j), D.price j z ≤ D.α j ^ 2 / (2 * D.β j) := by
          intro j
          have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (demand p j),
              HasDerivAt (fun z => D.α j * z - D.β j * z ^ 2 / 2) (D.price j x) x := by
            intro x _
            have h1 : HasDerivAt (fun z : ℝ => D.α j * z) (D.α j * 1) x :=
              (hasDerivAt_id x).const_mul (D.α j)
            have h2 : HasDerivAt (fun z : ℝ => D.β j * z ^ 2 / 2) (D.β j * (2 * x ^ 1) / 2) x :=
              (((hasDerivAt_pow 2 x).const_mul (D.β j)).div_const 2)
            have hsub := h1.sub h2
            have heq : D.α j * 1 - D.β j * (2 * x ^ 1) / 2 = D.price j x := by
              unfold AffineDemand.price; ring
            rwa [heq] at hsub
          have hi : IntervalIntegrable (fun z => D.price j z) MeasureTheory.volume 0 (demand p j) := by
            apply Continuous.intervalIntegrable; unfold AffineDemand.price; fun_prop
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
          have hb : 0 < D.β j := D.β_pos j
          have hsq : 0 ≤ D.β j / 2 * (demand p j - D.α j / D.β j) ^ 2 :=
            mul_nonneg (by linarith) (sq_nonneg _)
          have hid : D.α j ^ 2 / (2 * D.β j) -
              ((D.α j * demand p j - D.β j * demand p j ^ 2 / 2) - (D.α j * 0 - D.β j * 0 ^ 2 / 2)) =
              D.β j / 2 * (demand p j - D.α j / D.β j) ^ 2 := by
            field_simp; ring
          linarith
        have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hint j)
        linarith
      have hsw_le_W : sw ≤ W := by
        rw [← heff]
        exact le_csSup hbdd ⟨q, hq_lin.1, rfl⟩
      have hpoa2 : poa D (fun i => linearCost (c i)) q ≤ ENNReal.ofReal (poaBound n) := by
        unfold poa
        rw [heff]
        change (if W = 0 ∧ sw = 0 then (1 : ℝ≥0∞) else ENNReal.ofReal W / ENNReal.ofReal sw) ≤
          ENNReal.ofReal (poaBound n)
        rcases eq_or_lt_of_le hW_nonneg with hW0 | hWpos
        · have hsw0 : sw = 0 := le_antisymm (by linarith) (by rw [← hW0, mul_zero] at hsw_ge; exact hsw_ge)
          rw [if_pos ⟨hW0.symm, hsw0⟩, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hpoa_ge1
        · have hfac_pos : 0 < 2 * ((n : ℝ) + 2) / (3 * (n : ℝ) + 5) := by positivity
          have hsw_pos : 0 < sw := lt_of_lt_of_le (mul_pos hfac_pos hWpos) hsw_ge
          rw [if_neg (by intro h; linarith [h.1]), ← ENNReal.ofReal_div_of_pos hsw_pos]
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ hsw_pos]
          have hpoa_eq : poaBound n = (3 * (n : ℝ) + 5) / (2 * ((n : ℝ) + 2)) := by
            unfold poaBound
            have h1 : 3 * (n : ℝ) + 6 ≠ 0 := by positivity
            have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
            field_simp
            ring
          rw [hpoa_eq]
          have h3n5 : (0 : ℝ) < 3 * (n : ℝ) + 5 := by positivity
          have h2n4 : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hsw_ge (le_of_lt (div_pos h3n5 h2n4))
          have hcancel : (3 * (n : ℝ) + 5) / (2 * ((n : ℝ) + 2)) *
              (2 * ((n : ℝ) + 2) / (3 * (n : ℝ) + 5) * W) = W := by
            field_simp
          linarith
      exact le_trans hpoa1 hpoa2
  · intro hn hm halpha
    let j₀ : Fin m := ⟨0, hm⟩
    let a : ℝ := D.α j₀
    have ha : ∀ j, D.α j = a := fun j => halpha j j₀
    have ha_pos : 0 < a := D.α_pos j₀
    exact ⟨fun i => linearCost (worstSlope n a 0 i),
      appendix_A3_tightness D hn hm a ha 0 (le_refl 0) ha_pos⟩
