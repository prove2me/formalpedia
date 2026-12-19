-- Prove2me | solution 1 for ChoresWMMS.ELB.wmms_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:56:43.441748+00:00
-- url     : https://prove2.me/submissions/32a5c5a0-cc55-4ce4-909b-83221d74bf73

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open Finset ChoresWMMS ChoresWMMS.ELB

namespace EWL

/-- Sum over nodes of groups `≤ ℓ` of a function of the group index. -/
theorem sum_nodes_le (K ℓ : ℕ) (hℓ : ℓ < K) (F : ℕ → ℝ) :
    ∑ y ∈ univ.filter (fun y : Node K => (y.1 : ℕ) ≤ ℓ), F (y.1 : ℕ) =
      ∑ b ∈ range (ℓ + 1), (2 : ℝ) ^ b * F b := by
  rw [Finset.sum_filter, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun a => ((2 ^ a : ℕ) : ℝ) * if a ≤ ℓ then F a else 0) K]
  rw [← Finset.sum_range_add_sum_Ico _ (show ℓ + 1 ≤ K by omega)]
  have h2 : ∑ k ∈ Ico (ℓ + 1) K, ((2 ^ k : ℕ) : ℝ) * (if k ≤ ℓ then F k else 0) = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    rw [Finset.mem_Ico] at hk; rw [if_neg (by omega), mul_zero]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.mem_range] at hk; rw [if_pos (by omega)]; push_cast; ring

theorem geom2 (ℓ : ℕ) : ∑ b ∈ range (ℓ + 1), (2 : ℝ) ^ b = 2 ^ (ℓ + 1) - 1 := by
  induction ℓ with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem card_nodes_le (K ℓ : ℕ) (hℓ : ℓ < K) :
    ((univ.filter (fun y : Node K => (y.1 : ℕ) ≤ ℓ)).card : ℝ) = 2 ^ (ℓ + 1) - 1 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  have := sum_nodes_le K ℓ hℓ (fun _ => 1)
  simp only [Nat.cast_one] at this ⊢
  rw [this]
  simp only [mul_one]
  exact geom2 ℓ

/-- Total weight of groups `≤ ℓ` is `t g^ℓ`. -/
theorem sum_weight (t : ℕ) (ht : 1 ≤ t) (ℓ : ℕ) :
    ∑ b ∈ range (ℓ + 1), (2 : ℝ) ^ b * (if b = 0 then (t : ℝ) else g t ^ (b - 1) / 2 ^ b) =
      t * g t ^ ℓ := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have htne : (t : ℝ) ≠ 0 := htpos.ne'
    rw [mul_div_cancel₀ _ h2, pow_succ]
    unfold g
    field_simp
    all_goals (try ring)

/-- `P(ℓ) = ∑_{b ≤ ℓ} 2^b / 2^max(a,b)`. -/
theorem sum_cost (a ℓ : ℕ) :
    ∑ b ∈ range (ℓ + 1), (2 : ℝ) ^ b * (1 / 2 ^ max a b) =
      if ℓ < a then ((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ a
      else ((2 : ℝ) ^ (a + 1) - 1) / 2 ^ a + ((ℓ - a : ℕ) : ℝ) := by
  have h2a : (2 : ℝ) ^ a ≠ 0 := by positivity
  induction ℓ with
  | zero =>
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; norm_num
    · rw [if_pos ha]; simp [max_eq_left ha.le]
      all_goals (try ring)
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : n + 1 < a
    · rw [if_pos (by omega), if_pos h1, max_eq_left h1.le]
      field_simp
      all_goals (try ring)
    · by_cases h2 : n + 1 = a
      · rw [if_pos (by omega), if_neg h1, max_eq_left (le_of_eq h2)]
        subst h2
        simp only [Nat.sub_self, Nat.cast_zero, add_zero]
        field_simp
        all_goals (try ring)
      · rw [if_neg (by omega), if_neg h1, max_eq_right (by omega)]
        have : (n + 1 - a : ℕ) = (n - a : ℕ) + 1 := by omega
        rw [this]; push_cast
        field_simp
        all_goals (try ring)


theorem g_ge_one (t : ℕ) (ht : 1 ≤ t) : 1 ≤ g t := by
  unfold g; have : (0 : ℝ) < t := by exact_mod_cast ht
  have := one_div_pos.mpr this; linarith

theorem g_le_two (t : ℕ) (ht : 1 ≤ t) : g t ≤ 2 := by
  unfold g; have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have : 1 / (t : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
  linarith

end EWL

open EWL

theorem solution (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) (x : Node K)
    (hx : (x.1 : ℕ) + t ≤ K) :
    (if (x.1 : ℕ) = 0 then (t : ℝ) / g t ^ (t - 1) else 1 / (g t ^ (t - 1) * 2 ^ (x.1 : ℕ)))
      ≤ WMMS (inst t K) x := by
  classical
  set a : ℕ := (x.1 : ℕ) with ha_def
  have hg1 := g_ge_one t (by omega)
  have hg2 := g_le_two t (by omega)
  have hgpos : 0 < g t := by linarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  set L : ℕ := if a = 0 then t + 1 else a + t with hL
  have hL2 : 2 ≤ L := by rw [hL]; split_ifs <;> omega
  have hLK : L ≤ K := by rw [hL]; split_ifs <;> omega
  have haL : a + 1 ≤ L := by rw [hL]; split_ifs <;> omega
  have hwpos : ∀ y : Node K, 0 < (inst t K).w y := by
    intro y; show 0 < weight t y; unfold weight; split_ifs
    · exact htpos
    · exact div_pos (pow_pos hgpos _) (by positivity)
  have hcnn : ∀ y h : Node K, 0 ≤ (inst t K).v y h := fun y h => by
    show 0 ≤ cost y h; unfold cost; positivity
  have hwlate : ∀ y : Node K, L - 1 ≤ (y.1 : ℕ) →
      (inst t K).w y ≤ g t ^ (L - 2) / 2 ^ (L - 1) := by
    intro y hy
    show weight t y ≤ _
    unfold weight
    rw [if_neg (by omega)]
    set d := (y.1 : ℕ) - (L - 1) with hd
    have hc : (y.1 : ℕ) - 1 = (L - 2) + d := by omega
    have hc2 : (y.1 : ℕ) = (L - 1) + d := by omega
    rw [hc, hc2, pow_add, pow_add, mul_div_mul_comm]
    have : g t ^ d / 2 ^ d ≤ 1 := by
      rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ hgpos.le hg2 d
    calc g t ^ (L - 2) / 2 ^ (L - 1) * (g t ^ d / 2 ^ d)
        ≤ g t ^ (L - 2) / 2 ^ (L - 1) * 1 := by gcongr
      _ = _ := mul_one _
  have hgL : 0 < g t ^ (L - 2) := pow_pos hgpos _
  have hkey : ∀ A : Node K → Node K, 1 / g t ^ (L - 2) ≤ unfairness (inst t K) x A := by
    intro A
    set τ := unfairness (inst t K) x A with hτ
    have hbin : ∀ y, (inst t K).cost x (bundle A y) ≤ τ * (inst t K).w y := by
      intro y
      have := Finset.le_sup' (fun j => (inst t K).cost x (bundle A j) / (inst t K).w j) (mem_univ y)
      rw [div_le_iff₀ (hwpos y)] at this
      exact this
    have hτ0 : 0 ≤ τ := by
      have h1 := hbin x
      have h0 : 0 ≤ (inst t K).cost x (bundle A x) :=
        Finset.sum_nonneg fun e _ => hcnn x e
      by_contra hneg; push Not at hneg
      have := mul_neg_of_neg_of_pos hneg (hwpos x)
      linarith
    rw [div_le_iff₀ hgL]
    by_cases hcase : ∃ h : Node K, (h.1 : ℕ) ≤ L - 1 ∧ L - 1 ≤ ((A h).1 : ℕ)
    · obtain ⟨h, hh1, hh2⟩ := hcase
      have h1 : (inst t K).v x h ≤ (inst t K).cost x (bundle A (A h)) := by
        unfold Instance.cost bundle
        exact Finset.single_le_sum (f := fun e => (inst t K).v x e) (fun e _ => hcnn x e) (by simp)
      have h2 : 1 / 2 ^ (L - 1) ≤ (inst t K).v x h := by
        show 1 / (2 : ℝ) ^ (L - 1) ≤ cost x h
        unfold cost
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (max_le (by omega) hh1)
      have h3 := hbin (A h)
      have h4 := mul_le_mul_of_nonneg_left (hwlate (A h) hh2) hτ0
      have h5 : 1 / 2 ^ (L - 1) ≤ (τ * g t ^ (L - 2)) / 2 ^ (L - 1) := by
        have : τ * (g t ^ (L - 2) / 2 ^ (L - 1)) = (τ * g t ^ (L - 2)) / 2 ^ (L - 1) := by ring
        linarith
      rwa [div_le_div_iff_of_pos_right (by positivity)] at h5
    · push Not at hcase
      set S := univ.filter (fun h : Node K => (h.1 : ℕ) ≤ L - 1) with hS
      have hT : ∑ h ∈ S, (inst t K).v x h = ((2 : ℝ) ^ (a + 1) - 1) / 2 ^ a + ((L - 1 - a : ℕ) : ℝ) := by
        have := sum_nodes_le K (L - 1) (by omega) (fun b => 1 / (2 : ℝ) ^ max a b)
        rw [hS]
        refine this.trans ?_
        rw [sum_cost a (L - 1), if_neg (by omega)]
      have hTt : (t : ℝ) ≤ ∑ h ∈ S, (inst t K).v x h := by
        rw [hT]
        have h2a : (0 : ℝ) < 2 ^ a := by positivity
        by_cases ha0 : a = 0
        · have hL' : L = t + 1 := by rw [hL, if_pos ha0]
          rw [ha0, hL']; simp
        · have hL' : L = a + t := by rw [hL, if_neg ha0]
          rw [hL', show a + t - 1 - a = t - 1 by omega]
          have hfrac : ((2 : ℝ) ^ (a + 1) - 1) / 2 ^ a = 2 - 1 / 2 ^ a := by
            field_simp; ring
          have hle1 : 1 / (2 : ℝ) ^ a ≤ 1 := by
            rw [div_le_one h2a]; exact one_le_pow₀ (by norm_num)
          rw [hfrac, Nat.cast_sub (by omega)]
          push_cast
          linarith
      have hfib : ∑ h ∈ S, (inst t K).v x h
          ≤ ∑ y ∈ univ.filter (fun y : Node K => (y.1 : ℕ) ≤ L - 2), (inst t K).cost x (bundle A y) := by
        rw [← Finset.sum_fiberwise S A (fun h => (inst t K).v x h), Finset.sum_filter]
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs with hy
        · unfold Instance.cost bundle
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢; exact hh.2
          · intro h _ _; exact hcnn x h
        · apply le_of_eq
          apply Finset.sum_eq_zero
          intro h hh
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          have := hcase h hh.1
          rw [hh.2] at this
          omega
      have hcap : ∑ y ∈ univ.filter (fun y : Node K => (y.1 : ℕ) ≤ L - 2), (inst t K).cost x (bundle A y)
          ≤ τ * (t * g t ^ (L - 2)) := by
        have hw := sum_nodes_le K (L - 2) (by omega)
          (fun b : ℕ => if b = 0 then (t : ℝ) else g t ^ (b - 1) / 2 ^ b)
        rw [sum_weight t (by omega) (L - 2)] at hw
        calc _ ≤ ∑ y ∈ univ.filter (fun y : Node K => (y.1 : ℕ) ≤ L - 2), τ * (inst t K).w y :=
              Finset.sum_le_sum fun y _ => hbin y
          _ = τ * (t * g t ^ (L - 2)) := by rw [← Finset.mul_sum]; congr 1
      have := hTt.trans (hfib.trans hcap)
      have h' : (t : ℝ) * 1 ≤ t * (τ * g t ^ (L - 2)) := by nlinarith
      exact le_of_mul_le_mul_left h' htpos
  -- conclude
  have hW : (inst t K).w x * (1 / g t ^ (L - 2)) ≤ WMMS (inst t K) x := by
    unfold WMMS
    exact mul_le_mul_of_nonneg_left (Finset.le_inf' _ _ fun A _ => hkey A) (hwpos x).le
  refine le_trans (le_of_eq ?_) hW
  show _ = weight t x * (1 / g t ^ (L - 2))
  unfold weight
  by_cases ha0 : a = 0
  · rw [if_pos ha0, if_pos ha0]
    have hL' : L = t + 1 := by rw [hL, if_pos ha0]
    rw [hL', show t + 1 - 2 = t - 1 by omega]; ring
  · rw [if_neg ha0, if_neg ha0]
    have hL' : L = a + t := by rw [hL, if_neg ha0]
    rw [hL', show a + t - 2 = (a - 1) + (t - 1) by omega, pow_add]
    have : (0 : ℝ) < g t ^ (a - 1) := pow_pos hgpos _
    field_simp
    rw [ha_def]
