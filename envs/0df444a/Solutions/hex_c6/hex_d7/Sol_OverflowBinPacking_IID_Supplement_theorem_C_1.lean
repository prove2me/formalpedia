-- Prove2me | solution 1 for OverflowBinPacking.IID.Supplement.theorem_C_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:54:03.102068+00:00
-- url     : https://prove2.me/submissions/d5cab79d-2b12-4efe-8ccf-672decfad28f

import Mathlib
import Definitions.hex_a9.hex_70.Def_OverflowBinPacking_IID_Supplement_Threshold

open OverflowBinPacking
open OverflowBinPacking.IID
open OverflowBinPacking.IID.Supplement

open MeasureTheory
set_option maxHeartbeats 0

theorem solution (ν : Measure ℝ) (C : ℝ) (hC : 1 ≤ C)
    (hν : FiniteNonnegativeLaw ν) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ ∀ n : ℕ,
      IsPolicy (thresholdRule (n := n) α) ∧
      OneActive (thresholdRule (n := n) α) ∧
      ∀ a : Rule n, IsPolicy a → OneActive a →
        cost (fun _ => ν) C (thresholdRule (n := n) α) ≤ cost (fun _ => ν) C a + 1 := by
          have B_ACOE (S : Finset ℝ) (w : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hS0 : ∀ s ∈ S, 0 ≤ s)
              (hw : ∀ s, 0 ≤ w s) (hwsum : ∑ s ∈ S, w s = 1) :
              ∃ g : ℝ, ∃ h : ℝ → ℝ, ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ (∀ ℓ, h ℓ ≤ 0) ∧ (∀ ℓ, 0 ≤ ℓ → -1 ≤ h ℓ) ∧
                (∀ ℓ, α < ℓ → h ℓ = 0) ∧
                g = 1 + ∑ s ∈ S, w s * (C * (if 1 < s then 1 else 0) + h s) ∧
                (∀ ℓ, 0 ≤ ℓ → ℓ ≤ 1 →
                  g + h ℓ ≤ ∑ s ∈ S, w s * (C * (if 1 < ℓ + s then 1 else 0) + h (ℓ + s))) ∧
                (∀ ℓ, 0 ≤ ℓ → ℓ ≤ α →
                  ∑ s ∈ S, w s * (C * (if 1 < ℓ + s then 1 else 0) + h (ℓ + s)) ≤ g + h ℓ) := by
            set w0 : ℝ := ∑ s ∈ S.filter (fun s => ¬ 0 < s), w s with hw0def
            have split : ∀ F : ℝ → ℝ, ∑ s ∈ S, w s * F s =
                ∑ s ∈ S.filter (fun s => 0 < s), w s * F s + w0 * F 0 := by
              intro F
              rw [← Finset.sum_filter_add_sum_filter_not S (fun s => 0 < s)]
              congr 1
              rw [hw0def, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [Finset.mem_filter] at hs
              have : s = 0 := le_antisymm (not_lt.mp hs.2) (hS0 s hs.1)
              rw [this]
            have hsum1 : ∑ s ∈ S.filter (fun s => 0 < s), w s + w0 = 1 := by
              have := split (fun _ => 1); simp only [mul_one] at this; linarith
            have hw0nn : 0 ≤ w0 := Finset.sum_nonneg fun s _ => hw s
            have hpos_nn : 0 ≤ ∑ s ∈ S.filter (fun s => 0 < s), w s := Finset.sum_nonneg fun s _ => hw s
            rcases eq_or_lt_of_le (show w0 ≤ 1 by linarith) with hw1 | hw1
            · -- degenerate case: all mass at 0
              have hz : ∀ s ∈ S.filter (fun s => 0 < s), w s = 0 := by
                have h0 : ∑ s ∈ S.filter (fun s => 0 < s), w s = 0 := by linarith
                exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hw s).mp h0
              have hzF : ∀ F : ℝ → ℝ, ∑ s ∈ S, w s * F s = F 0 := by
                intro F; rw [split, hw1, Finset.sum_eq_zero fun s hs => by rw [hz s hs, zero_mul]]; ring
              refine ⟨0, fun ℓ => if ℓ ≤ 1 then -1 else 0, 1, zero_le_one, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro ℓ; dsimp only; split_ifs <;> norm_num
              · intro ℓ _; dsimp only; split_ifs <;> norm_num
              · intro ℓ hℓ; simp [not_le.mpr hℓ]
              · rw [hzF (fun s => C * (if 1 < s then 1 else 0) + (if s ≤ 1 then -1 else 0))]; norm_num
              · intro ℓ h0 h1
                rw [hzF (fun s => C * (if 1 < ℓ + s then 1 else 0) + (if ℓ + s ≤ 1 then -1 else 0))]
                simp [h1, not_lt.mpr h1]
              · intro ℓ h0 h1
                rw [hzF (fun s => C * (if 1 < ℓ + s then 1 else 0) + (if ℓ + s ≤ 1 then -1 else 0))]
                simp [h1, not_lt.mpr h1]
            · have hden : 0 < 1 - w0 := by linarith
              set T := S.filter (fun s => 0 < s) with hT
              obtain ⟨H, hH0, hHs⟩ : ∃ H : ℝ → ℕ → ℝ → ℝ, (∀ g ℓ, H g 0 ℓ = 0) ∧
                  (∀ g k ℓ, H g (k+1) ℓ = if ℓ ≤ 1 then min 0 ((∑ s ∈ T,
                    w s * (C * (if 1 < ℓ + s then 1 else 0) + H g k (ℓ + s)) - g) / (1 - w0)) else 0) :=
                ⟨fun g k => Nat.rec (fun _ => 0) (fun k f ℓ => if ℓ ≤ 1 then min 0 ((∑ s ∈ T,
                    w s * (C * (if 1 < ℓ + s then 1 else 0) + f (ℓ + s)) - g) / (1 - w0)) else 0) k,
                  fun _ _ => rfl, fun _ _ _ => rfl⟩
              have Hle0 : ∀ g k ℓ, H g k ℓ ≤ 0 := by
                intro g k; induction k with
                | zero => intro ℓ; rw [hH0]
                | succ k ih => intro ℓ; rw [hHs]; split_ifs
                               · exact min_le_left _ _
                               · exact le_rfl
              have Hgt1 : ∀ g k ℓ, 1 < ℓ → H g k ℓ = 0 := by
                intro g k ℓ hℓ; cases k with
                | zero => exact hH0 g ℓ
                | succ k => rw [hHs, if_neg (not_le.mpr hℓ)]
              have Hmono : ∀ g k, Monotone (H g k) := by
                intro g k; induction k with
                | zero => intro a b _; rw [hH0, hH0]
                | succ k ih =>
                  intro a b hab
                  by_cases hb : b ≤ 1
                  · rw [hHs, hHs, if_pos (le_trans hab hb), if_pos hb]
                    apply min_le_min_left
                    apply div_le_div_of_nonneg_right _ hden.le
                    apply sub_le_sub_right
                    apply Finset.sum_le_sum; intro s _
                    apply mul_le_mul_of_nonneg_left _ (hw s)
                    apply add_le_add
                    · apply mul_le_mul_of_nonneg_left _ hC
                      split_ifs with h1 h2 <;> first | linarith | norm_num
                    · exact ih (by linarith)
                  · rw [Hgt1 g (k+1) b (not_le.mp hb)]; exact Hle0 _ _ _
              -- positive atoms bounded below
              obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ s ∈ T, δ ≤ s := by
                rcases T.eq_empty_or_nonempty with hTe | hTn
                · exact ⟨1, one_pos, by simp [hTe]⟩
                · obtain ⟨m, hm, hmin⟩ := T.exists_min_image id hTn
                  refine ⟨m, ?_, fun s hs => hmin s hs⟩
                  have := (Finset.mem_filter.mp hm).2; exact this
              have Hstab : ∀ (g : ℝ) (k : ℕ) (ℓ : ℝ), 1 - (k:ℝ) * δ < ℓ → H g (k+1) ℓ = H g k ℓ := by
                intro g k; induction k with
                | zero => intro ℓ hℓ; simp at hℓ; rw [Hgt1 _ _ _ hℓ, hH0]
                | succ k ih =>
                  intro ℓ hℓ
                  by_cases h1 : ℓ ≤ 1
                  · rw [hHs g (k+1), hHs g k, if_pos h1, if_pos h1]
                    congr 3
                    refine Finset.sum_congr rfl fun s hs => ?_
                    rw [ih (ℓ + s) (by have := hδle s hs; push_cast at hℓ; nlinarith)]
                  · rw [Hgt1 _ _ _ (not_le.mp h1), Hgt1 _ _ _ (not_le.mp h1)]
              obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 < K * δ := by
                obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
                exact ⟨K, by rwa [div_lt_iff₀ hδ] at hK⟩
              have Hcont : ∀ k ℓ, Continuous (fun g => H g k ℓ) := by
                intro k; induction k with
                | zero => intro ℓ; simp only [hH0]; exact continuous_const
                | succ k ih =>
                  intro ℓ
                  simp only [hHs]
                  split_ifs
                  · exact continuous_const.min (((continuous_finsetSum _ fun s _ =>
                      continuous_const.mul (continuous_const.add (ih _))).sub continuous_id).div_const _)
                  · exact continuous_const
              have Hzero : ∀ k ℓ, H 0 k ℓ = 0 := by
                intro k; induction k with
                | zero => intro ℓ; exact hH0 0 ℓ
                | succ k ih =>
                  intro ℓ; rw [hHs]; split_ifs
                  · apply min_eq_left
                    apply div_nonneg _ hden.le
                    simp only [ih, add_zero, sub_zero]
                    exact Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (mul_nonneg hC (by split_ifs <;> norm_num))
                  · rfl
              -- IVT
              set φ : ℝ → ℝ := fun g => 1 + ∑ s ∈ S, w s * (C * (if 1 < s then 1 else 0) + H g K s) - g with hφ
              have φcont : Continuous φ := by
                exact (continuous_const.add (continuous_finsetSum _ fun s _ =>
                  continuous_const.mul (continuous_const.add (Hcont K s)))).sub continuous_id
              set g1 : ℝ := 1 + ∑ s ∈ S, w s * (C * (if 1 < s then 1 else 0)) with hg1
              have hg1nn : 0 ≤ g1 := by
                have : 0 ≤ ∑ s ∈ S, w s * (C * (if 1 < s then 1 else 0)) :=
                  Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (mul_nonneg hC (by split_ifs <;> norm_num))
                linarith
              have φ0 : 0 ≤ φ 0 := by
                simp only [hφ, Hzero, add_zero, sub_zero]
                have : 0 ≤ ∑ s ∈ S, w s * (C * (if 1 < s then 1 else 0)) :=
                  Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (mul_nonneg hC (by split_ifs <;> norm_num))
                linarith
              have φ1 : φ g1 ≤ 0 := by
                simp only [hφ, hg1]
                have : ∑ s ∈ S, w s * (C * (if 1 < s then 1 else 0) + H g1 K s) ≤
                    ∑ s ∈ S, w s * (C * (if 1 < s then 1 else 0)) :=
                  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by linarith [Hle0 g1 K s]) (hw s)
                linarith
              obtain ⟨g, -, hgφ⟩ : ∃ g ∈ Set.Icc 0 g1, φ g = 0 :=
                intermediate_value_Icc' hg1nn φcont.continuousOn ⟨φ1, φ0⟩
              set h := H g K with hhdef
              set Q : ℝ → ℝ := fun ℓ => ∑ s ∈ S, w s * (C * (if 1 < ℓ + s then 1 else 0) + h (ℓ + s)) with hQ
              have hg : g = 1 + ∑ s ∈ S, w s * (C * (if 1 < s then 1 else 0) + h s) := by
                simp only [hφ] at hgφ; linarith
              have hfix : ∀ ℓ, 0 ≤ ℓ → ℓ ≤ 1 → h ℓ = min 0 (Q ℓ - g) := by
                intro ℓ h0 h1
                have e1 : h ℓ = H g (K+1) ℓ := (Hstab g K ℓ (by linarith)).symm
                rw [hHs, if_pos h1] at e1
                have e2 : Q ℓ = ∑ s ∈ T, w s * (C * (if 1 < ℓ + s then 1 else 0) + h (ℓ + s)) + w0 * h ℓ := by
                  simp only [hQ]
                  rw [split (fun s => C * (if 1 < ℓ + s then 1 else 0) + h (ℓ + s))]
                  simp only [add_zero, if_neg (not_lt.mpr h1), mul_zero, zero_add]
                rw [e2]
                set R := ∑ s ∈ T, w s * (C * (if 1 < ℓ + s then 1 else 0) + h (ℓ + s))
                set u := (R - g) / (1 - w0) with hu
                have hRu : R - g = (1 - w0) * u := by rw [hu]; field_simp
                rcases le_or_gt u 0 with hu0 | hu0
                · rw [e1, min_eq_right hu0]
                  have : R + w0 * u - g = u := by linarith
                  rw [this, min_eq_right hu0]
                · rw [e1, min_eq_left hu0.le]
                  have : R + w0 * 0 - g = (1 - w0) * u := by linarith
                  rw [this, min_eq_left (mul_pos hden hu0).le]
              have hQmono : Monotone Q := by
                intro a b hab
                apply Finset.sum_le_sum; intro s _
                apply mul_le_mul_of_nonneg_left _ (hw s)
                apply add_le_add
                · apply mul_le_mul_of_nonneg_left _ hC
                  split_ifs with h1 h2 <;> first | linarith | norm_num
                · exact Hmono g K (by linarith)
              have hQ0 : Q 0 = g - 1 := by
                simp only [hQ, zero_add]; linarith
              -- left local constancy
              obtain ⟨P, hP⟩ : ∃ P : (ℝ → ℝ) → Prop, ∀ f, P f ↔
                  (∀ ℓ, ∃ ε > 0, ∀ ℓ', ℓ - ε < ℓ' → ℓ' ≤ ℓ → f ℓ' = f ℓ) := ⟨_, fun _ => Iff.rfl⟩
              have Pcomb : ∀ (f1 f2 : ℝ → ℝ) (F : ℝ → ℝ → ℝ), P f1 → P f2 → P (fun ℓ => F (f1 ℓ) (f2 ℓ)) := by
                intro f1 f2 F h1 h2
                rw [hP] at h1 h2 ⊢
                intro ℓ
                obtain ⟨e1, he1, k1⟩ := h1 ℓ
                obtain ⟨e2, he2, k2⟩ := h2 ℓ
                refine ⟨min e1 e2, lt_min he1 he2, fun ℓ' a b => ?_⟩
                rw [k1 ℓ' (by linarith [min_le_left e1 e2]) b, k2 ℓ' (by linarith [min_le_right e1 e2]) b]
              have Pconst : ∀ c : ℝ, P (fun _ => c) := by
                intro c; rw [hP]; intro ℓ; exact ⟨1, one_pos, fun _ _ _ => rfl⟩
              have Pshift : ∀ f (s : ℝ), P f → P (fun ℓ => f (ℓ + s)) := by
                intro f s hf; rw [hP] at hf ⊢; intro ℓ
                obtain ⟨e, he, k⟩ := hf (ℓ + s)
                exact ⟨e, he, fun ℓ' a b => k _ (by linarith) (by linarith)⟩
              have Pind : ∀ s : ℝ, P (fun ℓ => if 1 < ℓ + s then (1:ℝ) else 0) := by
                intro s; rw [hP]; intro ℓ
                by_cases h1 : 1 < ℓ + s
                · refine ⟨ℓ + s - 1, by linarith, fun ℓ' a b => ?_⟩
                  rw [if_pos h1, if_pos (by linarith)]
                · refine ⟨1, one_pos, fun ℓ' a b => ?_⟩
                  rw [if_neg h1, if_neg (by linarith)]
              have Pcut : ∀ f, P f → P (fun ℓ => if ℓ ≤ 1 then f ℓ else 0) := by
                intro f hf; rw [hP] at hf ⊢; intro ℓ
                by_cases h1 : ℓ ≤ 1
                · obtain ⟨e, he, k⟩ := hf ℓ
                  refine ⟨e, he, fun ℓ' a b => ?_⟩
                  rw [if_pos h1, if_pos (by linarith), k ℓ' a b]
                · refine ⟨ℓ - 1, by linarith, fun ℓ' a b => ?_⟩
                  rw [if_neg h1, if_neg (by linarith)]
              have Psum : ∀ (U : Finset ℝ) (f : ℝ → ℝ → ℝ), (∀ s, P (f s)) → P (fun ℓ => ∑ s ∈ U, f s ℓ) := by
                intro U f hf
                induction U using Finset.induction_on with
                | empty => simpa using Pconst 0
                | insert a U ha ih =>
                  simp only [Finset.sum_insert ha]
                  exact Pcomb _ _ (· + ·) (hf a) ih
              have PH : ∀ k, P (H g k) := by
                intro k; induction k with
                | zero =>
                  have : H g 0 = fun _ => 0 := funext (hH0 g)
                  rw [this]; exact Pconst 0
                | succ k ih =>
                  have : H g (k+1) = fun ℓ => if ℓ ≤ 1 then min 0 ((∑ s ∈ T,
                    w s * (C * (if 1 < ℓ + s then 1 else 0) + H g k (ℓ + s)) - g) / (1 - w0)) else 0 :=
                    funext (hHs g k)
                  rw [this]
                  apply Pcut
                  apply Pcomb _ _ (fun a _ => min 0 ((a - g) / (1 - w0))) _ (Pconst 0)
                  apply Psum
                  intro s
                  exact Pcomb _ _ (fun a b => w s * (C * a + b)) (Pind s) (Pshift _ s ih)
              have PQ : P Q := by
                apply Psum
                intro s
                exact Pcomb _ _ (fun a b => w s * (C * a + b)) (Pind s) (Pshift _ s (PH K))
              -- α
              set A : Set ℝ := {ℓ | 0 ≤ ℓ ∧ ℓ ≤ 1 ∧ Q ℓ ≤ g} with hA
              have hA0 : (0:ℝ) ∈ A := ⟨le_rfl, zero_le_one, by rw [hQ0]; linarith⟩
              have hAbdd : BddAbove A := ⟨1, fun ℓ hℓ => hℓ.2.1⟩
              set α := sSup A with hα
              have hα0 : 0 ≤ α := le_csSup hAbdd hA0
              have hα1 : α ≤ 1 := csSup_le ⟨0, hA0⟩ fun ℓ hℓ => hℓ.2.1
              have hQα : Q α ≤ g := by
                obtain ⟨e, he, k⟩ := (hP Q).mp PQ α
                obtain ⟨ℓ0, hℓ0A, hℓ0⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ (show α - e < α by linarith)
                rw [← k ℓ0 hℓ0 (le_csSup hAbdd hℓ0A)]
                exact hℓ0A.2.2
              refine ⟨g, h, α, hα0, hα1, fun ℓ => Hle0 g K ℓ, ?_, ?_, hg, ?_, ?_⟩
              · intro ℓ h0
                by_cases h1 : ℓ ≤ 1
                · rw [hfix ℓ h0 h1]
                  have := hQmono h0
                  rw [hQ0] at this
                  exact le_min (by norm_num) (by linarith)
                · rw [hhdef, Hgt1 _ _ _ (not_le.mp h1)]; norm_num
              · intro ℓ hℓ
                by_cases h1 : ℓ ≤ 1
                · have h0 : 0 ≤ ℓ := by linarith
                  rw [hfix ℓ h0 h1]
                  have : ¬ Q ℓ ≤ g := fun hq => absurd (le_csSup hAbdd ⟨h0, h1, hq⟩) (not_le.mpr hℓ)
                  exact min_eq_left (by linarith [not_le.mp this])
                · rw [hhdef, Hgt1 _ _ _ (not_le.mp h1)]
              · intro ℓ h0 h1
                rw [hfix ℓ h0 h1]
                have := min_le_right 0 (Q ℓ - g)
                simp only [hQ] at this ⊢; linarith
              · intro ℓ h0 h1
                have hq : Q ℓ ≤ g := le_trans (hQmono h1) hQα
                rw [hfix ℓ h0 (le_trans h1 hα1), min_eq_right (by linarith)]
                simp only [hQ]; linarith
          have B_LM (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Finset ℝ) (hSc : ν (↑S)ᶜ = 0) (n : ℕ)
              (f : (Fin n → ℝ) → ℝ) :
              ∫ x, f x ∂(Measure.pi fun _ : Fin n => ν) =
                ∑ x ∈ Fintype.piFinset (fun _ : Fin n => S), (∏ i, ν.real {x i}) * f x := by
            have hA : ∀ A : Set ℝ, ν A = ∑ y ∈ S, ν {y} * A.indicator 1 y := by
              intro A
              classical
              rw [← measure_inter_conull (s := A) hSc]
              have : A ∩ (↑S : Set ℝ) = ↑(S.filter (· ∈ A)) := by
                ext y; simp [and_comm]
              rw [this, ← sum_measure_singleton, Finset.sum_filter]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              by_cases hy : y ∈ A <;> simp [hy]
            have hpi : Measure.pi (fun _ : Fin n => ν) =
                ∑ x ∈ Fintype.piFinset (fun _ : Fin n => S), (∏ i, ν {x i}) • Measure.dirac x := by
              refine Measure.pi_eq (fun s _ => ?_)
              rw [Finset.prod_congr rfl (fun i _ => hA (s i)), Finset.prod_univ_sum]
              rw [Measure.coe_finsetSum, Finset.sum_apply]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul, Finset.prod_mul_distrib]
              congr 1
              by_cases hx : x ∈ Set.univ.pi s
              · rw [Set.indicator_of_mem hx]
                simp only [Set.mem_pi, Set.mem_univ, true_implies] at hx
                simp [Set.indicator_of_mem (hx _)]
              · rw [Set.indicator_of_notMem hx]
                simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
                obtain ⟨i, hi⟩ := hx
                rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi])]
            rw [hpi, integral_finsetSum_measure]
            · refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_prod]
              rfl
            · intro x _
              refine Integrable.smul_measure ?_ (by simp [ENNReal.prod_ne_top, measure_ne_top])
              refine ⟨(aestronglyMeasurable_const (b := f x)).congr (ae_eq_dirac f).symm, ?_⟩
              simp [HasFiniteIntegral]
          have B_WSUM (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Finset ℝ) (hSc : ν (↑S)ᶜ = 0) :
              ∑ s ∈ S, ν.real {s} = 1 := by
            have h1 : ν (↑S : Set ℝ) = 1 := by
              have := measure_inter_conull (s := Set.univ) hSc
              simpa using this
            have h2 : ∑ s ∈ S, ν {s} = 1 := by rw [sum_measure_singleton]; exact h1
            simp only [Measure.real]
            rw [← ENNReal.toReal_sum (fun s _ => measure_ne_top ν _), h2]; simp
          have B_LU (S : Finset ℝ) (w : ℝ → ℝ) (hwsum : ∑ s ∈ S, w s = 1) (n : ℕ)
              (F : (Fin n → ℝ) → ℝ) (t : Fin n) :
              ∑ x ∈ Fintype.piFinset (fun _ : Fin n => S), (∏ i, w (x i)) * F x =
                ∑ x ∈ Fintype.piFinset (fun _ : Fin n => S),
                  (∏ i, w (x i)) * ∑ s ∈ S, w s * F (Function.update x t s) := by
            have hW : ∀ (x : Fin n → ℝ) (s : ℝ),
                (∏ i, w (x i)) * w s = (∏ i, w (Function.update x t s i)) * w (x t) := by
              intro x s
              rw [Fintype.prod_eq_mul_prod_compl t (fun i => w (x i)),
                Fintype.prod_eq_mul_prod_compl t (fun i => w (Function.update x t s i))]
              have : ∏ i ∈ ({t}ᶜ : Finset (Fin n)), w (Function.update x t s i)
                  = ∏ i ∈ ({t}ᶜ : Finset (Fin n)), w (x i) := by
                apply Finset.prod_congr rfl
                intro i hi
                have : i ≠ t := by simpa using hi
                rw [Function.update_of_ne this]
              rw [this, Function.update_self]
              ring
            have hR : ∑ x ∈ Fintype.piFinset (fun _ : Fin n => S),
                  (∏ i, w (x i)) * ∑ s ∈ S, w s * F (Function.update x t s)
                = ∑ p ∈ Fintype.piFinset (fun _ : Fin n => S) ×ˢ S,
                    (∏ i, w (Function.update p.1 t p.2 i)) * w (p.1 t) * F (Function.update p.1 t p.2) := by
              rw [Finset.sum_product]
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro s _
              rw [← hW]; ring
            have hB : ∑ p ∈ Fintype.piFinset (fun _ : Fin n => S) ×ˢ S,
                    (∏ i, w (Function.update p.1 t p.2 i)) * w (p.1 t) * F (Function.update p.1 t p.2)
                = ∑ q ∈ Fintype.piFinset (fun _ : Fin n => S) ×ˢ S, (∏ i, w (q.1 i)) * w q.2 * F q.1 := by
              apply Finset.sum_nbij' (fun p => (Function.update p.1 t p.2, p.1 t))
                (fun q => (Function.update q.1 t q.2, q.1 t))
              · intro p hp
                simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
                refine ⟨fun i => ?_, hp.1 t⟩
                by_cases h : i = t
                · subst h; simpa using hp.2
                · rw [Function.update_of_ne h]; exact hp.1 i
              · intro p hp
                simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
                refine ⟨fun i => ?_, hp.1 t⟩
                by_cases h : i = t
                · subst h; simpa using hp.2
                · rw [Function.update_of_ne h]; exact hp.1 i
              · intro p _
                simp
              · intro p _
                simp
              · intro p _
                rfl
            rw [hR, hB, Finset.sum_product]
            apply Finset.sum_congr rfl
            intro y _
            have : ∑ r ∈ S, (∏ i, w (y i)) * w r * F y = (∏ i, w (y i)) * F y * ∑ r ∈ S, w r := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
            simp only at this ⊢
            rw [this, hwsum, mul_one]
          have B_THRMEAS (α : ℝ) (n : ℕ) : MeasurableRule (thresholdRule (n := n) α) := by
            have hU : ∀ (q : List (Fin n)) (j : Fin n) (i : ℕ),
                Measurable (fun x : Fin n → ℝ => usage (fun k (_ : Fin n → ℝ) => (q[k.val]?).getD k) x j i) := by
              intro q j i
              unfold usage
              exact Finset.measurable_sum _ (fun k _ => measurable_pi_apply k)
            have hCh : ∀ (q : List (Fin n)) (i : Fin n),
                Measurable (fun x : Fin n → ℝ => thresholdChoice α x q i) := by
              intro q i
              unfold thresholdChoice
              cases q.getLast? with
              | none => exact measurable_const
              | some j =>
                exact Measurable.ite (measurableSet_le (hU q j i) measurable_const) measurable_const
                  measurable_const
            have hP : ∀ t (p : List (Fin n)), MeasurableSet {x : Fin n → ℝ | thresholdPrefix α x t = p} := by
              intro t
              induction t with
              | zero => intro p; exact MeasurableSet.const ([] = p)
              | succ t ih =>
                intro p
                by_cases h : t < n
                · have : {x : Fin n → ℝ | thresholdPrefix α x (t + 1) = p} =
                      ⋃ q : List (Fin n), ({x | thresholdPrefix α x t = q} ∩
                        (fun x => thresholdChoice α x q ⟨t, h⟩) ⁻¹' {c | q ++ [c] = p}) := by
                    ext x
                    simp only [thresholdPrefix, h, dif_pos, Set.mem_setOf_eq, Set.mem_iUnion,
                      Set.mem_inter_iff, Set.mem_preimage]
                    constructor
                    · intro hx; exact ⟨_, rfl, hx⟩
                    · rintro ⟨q, hq, hx⟩; subst hq; exact hx
                  rw [this]
                  exact MeasurableSet.iUnion fun q => (ih q).inter
                    ((hCh q ⟨t, h⟩) (MeasurableSet.of_discrete))
                · have : {x : Fin n → ℝ | thresholdPrefix α x (t + 1) = p} =
                      {x | thresholdPrefix α x t = p} := by
                    ext x
                    simp only [thresholdPrefix, h, dif_neg, not_false_eq_true, Set.mem_setOf_eq]
                  rw [this]; exact ih p
            intro i j
            have : {x : Fin n → ℝ | thresholdRule α i x = j} =
                ⋃ p : List (Fin n), ({x | thresholdPrefix α x (i.val + 1) = p} ∩
                  {_x | (p[i.val]?).getD i = j}) := by
              ext x
              simp only [thresholdRule, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
              constructor
              · intro hx; exact ⟨_, rfl, hx⟩
              · rintro ⟨q, hq, hx⟩; subst hq; exact hx
            rw [this]
            exact MeasurableSet.iUnion fun p => (hP _ p).inter (MeasurableSet.const _)
          have B_THR (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
              Nonanticipative (thresholdRule (n := n) α) ∧ Feasible (thresholdRule (n := n) α) ∧
              OneActive (thresholdRule (n := n) α) ∧
              ∀ (x : Fin n → ℝ) (t : Fin n) (ht : 0 < t.val),
                (thresholdRule α t x = thresholdRule α ⟨t.val - 1, by omega⟩ x ↔
                  usage (thresholdRule α) x (thresholdRule α ⟨t.val - 1, by omega⟩ x) t ≤ α) := by
            have KK : ∀ x : Fin n → ℝ, ∀ i : Fin n, thresholdRule α i x = if h : i.val = 0 then i else
                (if usage (thresholdRule α) x (thresholdRule α ⟨i.val-1, by omega⟩ x) i ≤ α
                  then thresholdRule α ⟨i.val-1, by omega⟩ x else i) := by
              intro x
              have hS : ∀ t, thresholdPrefix α x (t+1) = if h : t < n then thresholdPrefix α x t ++ [thresholdChoice α x (thresholdPrefix α x t) ⟨t, h⟩] else thresholdPrefix α x t := by
                intro t; rfl
              have L1 : ∀ t, (thresholdPrefix α x t).length = min t n := by
                intro t; induction t with
                | zero => simp [thresholdPrefix]
                | succ t ih =>
                  rw [hS]; split_ifs with h
                  · simp [ih]; omega
                  · rw [ih]; omega
              have L4 : ∀ t (k : Fin n), k.val < t → ((thresholdPrefix α x t)[k.val]?).getD k = thresholdRule α k x := by
                intro t; induction t with
                | zero => intro k hk; omega
                | succ t ih =>
                  intro k hk
                  by_cases hkt : k.val < t
                  · rw [← ih k hkt, hS]; split_ifs with h
                    · rw [List.getElem?_append_left (by rw [L1]; omega)]
                    · rfl
                  · have : k.val = t := by omega
                    unfold thresholdRule; rw [this]
              have K0 : ∀ i : Fin n, thresholdRule α i x = thresholdChoice α x (thresholdPrefix α x i.val) i := by
                intro i
                unfold thresholdRule; rw [hS, dif_pos i.isLt]
                rw [List.getElem?_append_right (by rw [L1]; omega)]
                simp [L1]
              have K : ∀ i : Fin n, thresholdRule α i x = if h : i.val = 0 then i else
                  (if usage (thresholdRule α) x (thresholdRule α ⟨i.val-1, by omega⟩ x) i ≤ α
                    then thresholdRule α ⟨i.val-1, by omega⟩ x else i) := by
                intro i
                rw [K0]
                by_cases h0 : i.val = 0
                · rw [dif_pos h0]; unfold thresholdChoice; rw [h0]; rfl
                · rw [dif_neg h0]
                  have hi : i.val = (i.val - 1) + 1 := by omega
                  have hlast : (thresholdPrefix α x i.val).getLast? = some (thresholdRule α ⟨i.val-1, by omega⟩ x) := by
                    have key : ∀ m (hm : m < n), (thresholdPrefix α x (m+1)).getLast? =
                        some (thresholdChoice α x (thresholdPrefix α x m) ⟨m, hm⟩) := by
                      intro m hm; rw [hS, dif_pos hm]; simp
                    have := key (i.val-1) (by omega)
                    rw [show i.val - 1 + 1 = i.val by omega] at this
                    rw [this, K0]
                  have hus : ∀ j, usage (fun k _ => ((thresholdPrefix α x i.val)[k.val]?).getD k) x j i
                      = usage (thresholdRule α) x j i := by
                    intro j; unfold usage
                    apply Finset.sum_congr _ (fun _ _ => rfl)
                    apply Finset.filter_congr
                    intro k _
                    constructor
                    · rintro ⟨hk, he⟩; refine ⟨hk, ?_⟩; rw [← L4 i.val k hk]; exact he
                    · rintro ⟨hk, he⟩; refine ⟨hk, ?_⟩; show ((thresholdPrefix α x i.val)[k.val]?).getD k = j
                      rw [L4 i.val k hk]; exact he
                  unfold thresholdChoice; rw [hlast]; simp only [hus]
              exact K
            have LE : ∀ x (m : ℕ) (i : Fin n), i.val = m → (thresholdRule α i x).val ≤ i.val := by
              intro x m
              induction m using Nat.strong_induction_on with
              | _ m ih =>
                intro i hi
                have := KK x i
                split_ifs at this with h0 hu
                · rw [this]
                · rw [this]; have := ih (i.val - 1) (by omega) ⟨i.val-1, by omega⟩ rfl; simp at this ⊢; omega
                · rw [this]
            have STM : ∀ x (i : Fin n) (h : 0 < i.val), thresholdRule α ⟨i.val-1, by omega⟩ x ≤ thresholdRule α i x := by
              intro x i h
              have := KK x i
              rw [dif_neg (by omega)] at this
              split_ifs at this with hu
              · rw [this]
              · rw [this]; have := LE x _ ⟨i.val-1, by omega⟩ rfl
                rw [Fin.le_def]; simp at this; omega
            have MONO : ∀ x (d : ℕ) (i j : Fin n), j.val = i.val + d → thresholdRule α i x ≤ thresholdRule α j x := by
              intro x d
              induction d with
              | zero => intro i j h; rw [show j = i from Fin.ext (by omega)]
              | succ d ih =>
                intro i j h
                exact le_trans (ih i ⟨j.val - 1, by omega⟩ (by simp; omega)) (STM x j (by omega))
            refine ⟨?_, ?_, ?_, ?_⟩
            · have NA : ∀ m (i : Fin n), i.val = m → ∀ x y : Fin n → ℝ, (∀ k : Fin n, k < i → x k = y k) →
                  thresholdRule α i x = thresholdRule α i y := by
                intro m
                induction m using Nat.strong_induction_on with
                | _ m ih =>
                  intro i hi x y hxy
                  rw [KK x i, KK y i]
                  by_cases h0 : i.val = 0
                  · rw [dif_pos h0, dif_pos h0]
                  · rw [dif_neg h0, dif_neg h0]
                    have e1 : thresholdRule α ⟨i.val-1, by omega⟩ x = thresholdRule α ⟨i.val-1, by omega⟩ y :=
                      ih (i.val-1) (by omega) _ rfl x y (fun k hk => hxy k (by rw [Fin.lt_def] at hk ⊢; simp at hk; omega))
                    have e2 : ∀ j, usage (thresholdRule α) x j i = usage (thresholdRule α) y j i := by
                      intro j; unfold usage
                      have hf : Finset.univ.filter (fun k : Fin n => (k : ℕ) < i ∧ thresholdRule α k x = j)
                          = Finset.univ.filter (fun k : Fin n => (k : ℕ) < i ∧ thresholdRule α k y = j) := by
                        apply Finset.filter_congr
                        intro k _
                        constructor
                        · rintro ⟨hk, he⟩; refine ⟨hk, ?_⟩
                          rw [← ih k.val (by omega) k rfl x y (fun k' hk' => hxy k' (by rw [Fin.lt_def] at hk' ⊢; omega))]; exact he
                        · rintro ⟨hk, he⟩; refine ⟨hk, ?_⟩
                          rw [ih k.val (by omega) k rfl x y (fun k' hk' => hxy k' (by rw [Fin.lt_def] at hk' ⊢; omega))]; exact he
                      rw [hf]
                      apply Finset.sum_congr rfl
                      intro k hk
                      simp only [Finset.mem_filter] at hk
                      exact hxy k (by rw [Fin.lt_def]; exact hk.2.1)
                    rw [e1, e2]
              intro i x y hxy
              exact NA i.val i rfl x y hxy
            · intro x i
              have := KK x i
              split_ifs at this with h0 hu
              · unfold usage
                rw [Finset.sum_eq_zero (fun k hk => by simp only [Finset.mem_filter] at hk; omega)]
                norm_num
              · rw [this]; linarith
              · rw [this]; unfold usage
                have : Finset.univ.filter (fun k : Fin n => (k : ℕ) < i ∧ thresholdRule α k x = i) = ∅ := by
                  apply Finset.filter_eq_empty_iff.mpr
                  rintro k - ⟨hk, he⟩
                  have := LE x k.val k rfl
                  rw [he] at this; omega
                rw [this]; simp
            · intro x i j k hij hjk hik
              have h1 := MONO x (j.val - i.val) i j (by rw [Fin.le_def] at hij; omega)
              have h2 := MONO x (k.val - j.val) j k (by rw [Fin.le_def] at hjk; omega)
              rw [← hik] at h2
              exact le_antisymm h2 h1
            · intro x t ht
              have := KK x t
              rw [dif_neg (by omega)] at this
              split_ifs at this with hu
              · exact ⟨fun _ => hu, fun _ => this⟩
              · refine ⟨fun heq => ?_, fun h => absurd h hu⟩
                rw [this] at heq
                have := LE x _ ⟨t.val-1, by omega⟩ rfl
                rw [← heq] at this; simp at this; omega
          have B_STEP (S : Finset ℝ) (w : ℝ → ℝ) (C g α : ℝ) (h : ℝ → ℝ) (hC : 0 ≤ C)
              (hS0 : ∀ s ∈ S, 0 ≤ s) (hw : ∀ s, 0 ≤ w s) (hwsum : ∑ s ∈ S, w s = 1)
              (hle0 : ∀ ℓ, h ℓ ≤ 0) (hzero : ∀ ℓ, α < ℓ → h ℓ = 0)
              (hg : g = 1 + ∑ s ∈ S, w s * (C * (if 1 < s then 1 else 0) + h s))
              (hH2 : ∀ ℓ, 0 ≤ ℓ → ℓ ≤ 1 →
                  g + h ℓ ≤ ∑ s ∈ S, w s * (C * (if 1 < ℓ + s then 1 else 0) + h (ℓ + s)))
              (hH3 : ∀ ℓ, 0 ≤ ℓ → ℓ ≤ α →
                  ∑ s ∈ S, w s * (C * (if 1 < ℓ + s then 1 else 0) + h (ℓ + s)) ≤ g + h ℓ)
              (n : ℕ) (a : Rule n) (ha : IsPolicy a) (hoa : OneActive a)
              (x : Fin n → ℝ) (hx : ∀ i, x i ∈ S) (t : Fin n) :
              let Φ : (Fin n → ℝ) → ℕ → ℝ := fun y u =>
                (((Finset.univ.filter (fun k : Fin n => k.val < u)).image (fun k => a k y)).card : ℝ) +
                C * ((Finset.univ.filter (fun j : Fin n => 1 < usage a y j u)).card : ℝ) +
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 = u), h (usage a y (a k y) u)
              g ≤ ∑ s ∈ S, w s * (Φ (Function.update x t s) (t.val + 1) - Φ (Function.update x t s) t.val) ∧
              ((∀ (y : Fin n → ℝ) (u : Fin n) (hu : 0 < u.val),
                (a u y = a ⟨u.val - 1, by omega⟩ y ↔ usage a y (a ⟨u.val - 1, by omega⟩ y) u ≤ α)) →
                ∑ s ∈ S, w s * (Φ (Function.update x t s) (t.val + 1) - Φ (Function.update x t s) t.val) ≤ g) := by

            intro Φ
            obtain ⟨hNA, _, hFeas⟩ := ha
            -- generic usage increment
            have hU : ∀ (z : Fin n → ℝ) (j : Fin n),
                usage a z j (t.val + 1) = usage a z j t.val + if a t z = j then z t else 0 := by
              intro z j
              unfold usage
              rw [Finset.sum_filter, Finset.sum_filter]
              have : ∀ k ∈ (Finset.univ : Finset (Fin n)),
                  (if (k : ℕ) < t.val + 1 ∧ a k z = j then z k else 0) =
                  (if (k : ℕ) < t.val ∧ a k z = j then z k else 0) +
                    (if k = t then (if a t z = j then z t else 0) else 0) := by
                intro k _
                by_cases hk : k = t
                · subst hk; simp
                · have hne : (k : ℕ) ≠ t := fun h => hk (Fin.ext h)
                  have h2 : ((k : ℕ) < t.val + 1) ↔ (k : ℕ) < t.val := by omega
                  simp [hk, h2]
              rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
              simp
            -- nonanticipation for updates
            have hya : ∀ (s : ℝ) (k : Fin n), k.val ≤ t.val → a k (Function.update x t s) = a k x := by
              intro s k hk
              symm
              apply hNA
              intro m hm
              have hne : m ≠ t := by
                intro h; subst h; exact absurd hm (by rw [Fin.lt_def]; omega)
              rw [Function.update_of_ne hne]
            have hus : ∀ (s : ℝ) (j : Fin n), usage a (Function.update x t s) j t.val = usage a x j t.val := by
              intro s j
              unfold usage
              rw [Finset.sum_filter, Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro k _
              by_cases hk : (k : ℕ) < t.val
              · have hne : k ≠ t := fun h => by subst h; omega
                rw [hya s k hk.le, Function.update_of_ne hne]
              · simp [hk]
            set u0 := usage a x (a t x) t.val with hu0
            set E := (Finset.univ.filter (fun k : Fin n => k.val < t.val)).image (fun k => a k x) with hE
            set ι : ℝ := if a t x ∈ E then 0 else 1 with hι
            set Ψx : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 = t.val),
                h (usage a x (a k x) t.val) with hΨx
            have hfilt : Finset.univ.filter (fun k : Fin n => k.val < t.val + 1) =
                insert t (Finset.univ.filter (fun k : Fin n => k.val < t.val)) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
              omega
            have hfilt1 : Finset.univ.filter (fun k : Fin n => k.val + 1 = t.val + 1) = {t} := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
              omega
            have hpt : ∀ s ∈ S, Φ (Function.update x t s) (t.val + 1) - Φ (Function.update x t s) t.val =
                ι + (C * (if 1 < u0 + s then 1 else 0) + h (u0 + s)) - Ψx := by
              intro s _
              set y := Function.update x t s with hy
              have hyt : y t = s := Function.update_self t s x
              have hat : a t y = a t x := hya s t le_rfl
              -- image parts
              have himg_t : (Finset.univ.filter (fun k : Fin n => k.val < t.val)).image (fun k => a k y) = E := by
                apply Finset.image_congr
                intro k hk
                simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
                exact hya s k hk.le
              have himg_t1 : (((Finset.univ.filter (fun k : Fin n => k.val < t.val + 1)).image (fun k => a k y)).card : ℝ) =
                  (E.card : ℝ) + ι := by
                rw [hfilt, Finset.image_insert, himg_t, Finset.card_insert_eq_ite, hat, hι]
                split_ifs <;> push_cast <;> ring
              -- broken counts
              have hB_t : (Finset.univ.filter (fun j : Fin n => 1 < usage a y j t.val)) =
                  (Finset.univ.filter (fun j : Fin n => 1 < usage a x j t.val)) := by
                apply Finset.filter_congr
                intro j _
                rw [hus s j]
              have hB_t1 : ((Finset.univ.filter (fun j : Fin n => 1 < usage a y j (t.val + 1))).card : ℝ) =
                  ((Finset.univ.filter (fun j : Fin n => 1 < usage a x j t.val)).card : ℝ) +
                    (if 1 < u0 + s then 1 else 0) := by
                rw [Finset.card_filter, Finset.card_filter]
                push_cast
                have hfe : u0 ≤ 1 := hFeas x t
                have : ∀ j ∈ (Finset.univ : Finset (Fin n)),
                    (if 1 < usage a y j (t.val + 1) then (1 : ℝ) else 0) =
                    (if 1 < usage a x j t.val then (1 : ℝ) else 0) +
                      (if j = a t x then (if 1 < u0 + s then (1 : ℝ) else 0) else 0) := by
                  intro j _
                  rw [hU y j, hus s j, hat, hyt]
                  by_cases hj : j = a t x
                  · subst hj
                    have : ¬ (1 < u0) := not_lt.mpr hfe
                    simp [hu0] at this ⊢
                    simp [this]
                  · have hj' : ¬ a t x = j := fun h => hj h.symm
                    simp [hj, hj']
                rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
                simp
              have hΨ_t : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 = t.val),
                  h (usage a y (a k y) t.val) = Ψx := by
                apply Finset.sum_congr rfl
                intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                rw [hya s k (by omega), hus s]
              have hΨ_t1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 = t.val + 1),
                  h (usage a y (a k y) (t.val + 1)) = h (u0 + s) := by
                rw [hfilt1, Finset.sum_singleton, hU y, if_pos rfl, hus s, hat, hyt]
              have hΦt : Φ y t.val = (E.card : ℝ) +
                  C * ((Finset.univ.filter (fun j : Fin n => 1 < usage a x j t.val)).card : ℝ) + Ψx := by
                simp only [Φ]
                rw [himg_t, hB_t, hΨ_t]
              have hΦt1 : Φ y (t.val + 1) = ((E.card : ℝ) + ι) +
                  C * (((Finset.univ.filter (fun j : Fin n => 1 < usage a x j t.val)).card : ℝ) +
                    (if 1 < u0 + s then 1 else 0)) + h (u0 + s) := by
                simp only [Φ]
                rw [himg_t1, hB_t1, hΨ_t1]
              rw [hΦt, hΦt1]
              ring
            have key : ∑ s ∈ S, w s * (Φ (Function.update x t s) (t.val + 1) - Φ (Function.update x t s) t.val) =
                ι + ∑ s ∈ S, w s * (C * (if 1 < u0 + s then 1 else 0) + h (u0 + s)) - Ψx := by
              rw [Finset.sum_congr rfl (fun s hs => by rw [hpt s hs])]
              have : ∀ s ∈ S, w s * (ι + (C * (if 1 < u0 + s then 1 else 0) + h (u0 + s)) - Ψx) =
                  ι * w s + w s * (C * (if 1 < u0 + s then 1 else 0) + h (u0 + s)) - Ψx * w s := by
                intro s _; ring
              rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum, hwsum]
              ring
            rw [key]
            by_cases ht0 : t.val = 0
            · -- first item
              have hE0 : E = ∅ := by
                rw [hE]; simp [ht0]
              have hu00 : u0 = 0 := by
                rw [hu0]; unfold usage; simp [ht0]
              have hΨ0 : Ψx = 0 := by
                rw [hΨx]; apply Finset.sum_eq_zero; intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega
              have hι1 : ι = 1 := by rw [hι, hE0]; simp
              rw [hι1, hu00, hΨ0]
              simp only [zero_add]
              rw [← hg]
              constructor
              · linarith
              · intro _; linarith
            · have htp : t.val - 1 < n := by omega
              set p : Fin n := ⟨t.val - 1, htp⟩ with hp
              set ℓ := usage a x (a p x) t.val with hℓ
              have hΨp : Ψx = h ℓ := by
                rw [hΨx]
                have : Finset.univ.filter (fun k : Fin n => k.val + 1 = t.val) = {p} := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, hp]
                  omega
                rw [this, Finset.sum_singleton]
              have hℓ0 : 0 ≤ ℓ := by
                rw [hℓ]; unfold usage
                apply Finset.sum_nonneg; intro k _; exact hS0 _ (hx k)
              have hpE : a p x ∈ E := by
                rw [hE]; apply Finset.mem_image_of_mem
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp]; omega
              by_cases hre : a t x = a p x
              · have hι0 : ι = 0 := by rw [hι, if_pos (hre ▸ hpE)]
                have hu0ℓ : u0 = ℓ := by rw [hu0, hℓ, hre]
                have hℓ1 : ℓ ≤ 1 := by rw [← hu0ℓ]; exact hFeas x t
                rw [hι0, hu0ℓ, hΨp]
                constructor
                · have := hH2 ℓ hℓ0 hℓ1; linarith
                · intro hthr
                  have hle : ℓ ≤ α := ((hthr x t (by omega)).mp hre)
                  have := hH3 ℓ hℓ0 hle; linarith
              · have hnE : a t x ∉ E := by
                  intro hm
                  rw [hE] at hm
                  obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hm
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                  have := hoa x k p t (by rw [Fin.le_def]; simp [hp]; omega)
                    (by rw [Fin.le_def]; simp [hp]) hkeq
                  exact hre (by rw [this, hkeq])
                have hι1 : ι = 1 := by rw [hι, if_neg hnE]
                have hu00 : u0 = 0 := by
                  rw [hu0]; unfold usage
                  apply Finset.sum_eq_zero
                  intro k hk
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                  exact absurd (Finset.mem_image.mpr ⟨k, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk.1, hk.2⟩) hnE
                rw [hι1, hu00, hΨp]
                simp only [zero_add]
                rw [← hg] at *
                constructor
                · have := hle0 ℓ; linarith
                · intro hthr
                  have hnle : ¬ ℓ ≤ α := fun hle => hre ((hthr x t (by omega)).mpr hle)
                  have := hzero ℓ (lt_of_not_ge hnle)
                  linarith
          obtain ⟨hprob, S, hS0, hSc⟩ := hν
          set w : ℝ → ℝ := fun s => ν.real {s} with hwdef
          have hw : ∀ s, 0 ≤ w s := fun s => measureReal_nonneg
          have hwsum : ∑ s ∈ S, w s = 1 := B_WSUM ν S hSc
          obtain ⟨g, h, α, hα0, hα1, hle0, hge, hzero, hg, hH2, hH3⟩ :=
            B_ACOE S w C (by linarith) hS0 hw hwsum
          refine ⟨α, hα0, hα1, fun n => ?_⟩
          obtain ⟨hNA, hFe, hOA, hIff⟩ := B_THR α hα0 hα1 n
          have hPol : IsPolicy (thresholdRule (n := n) α) := ⟨hNA, B_THRMEAS α n, hFe⟩
          have hW0 : ∀ x : Fin n → ℝ, 0 ≤ ∏ i, w (x i) := fun x => Finset.prod_nonneg (fun i _ => hw _)
          have hWsum : ∑ x ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i, w (x i) = 1 := by
            rw [← Finset.prod_univ_sum]; simp [hwsum]
          have KEY : ∀ b : Rule n, IsPolicy b → OneActive b →
              ((n : ℝ) * g ≤ cost (fun _ => ν) C b) ∧
              ((∀ (y : Fin n → ℝ) (u : Fin n) (hu : 0 < u.val),
                (b u y = b ⟨u.val - 1, by omega⟩ y ↔ usage b y (b ⟨u.val - 1, by omega⟩ y) u ≤ α)) →
                cost (fun _ => ν) C b ≤ (n : ℝ) * g + 1) := by
            intro b hb hob
            set Φ : (Fin n → ℝ) → ℕ → ℝ := fun y u =>
              (((Finset.univ.filter (fun k : Fin n => k.val < u)).image (fun k => b k y)).card : ℝ) +
              C * ((Finset.univ.filter (fun j : Fin n => 1 < usage b y j u)).card : ℝ) +
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 = u), h (usage b y (b k y) u) with hΦ
            set P := Fintype.piFinset (fun _ : Fin n => S) with hP
            have hcost : cost (fun _ => ν) C b =
                ∑ x ∈ P, (∏ i, w (x i)) * ((numOpened b x : ℝ) + C * (numBroken b x : ℝ)) := by
              unfold cost; rw [B_LM ν S hSc n]
            have hΦn : ∀ x ∈ P, Φ x n ≤ (numOpened b x : ℝ) + C * (numBroken b x : ℝ) ∧
                (numOpened b x : ℝ) + C * (numBroken b x : ℝ) ≤ Φ x n + 1 := by
              intro x hx
              rw [Fintype.mem_piFinset] at hx
              have h1 : (Finset.univ.filter (fun k : Fin n => k.val < n)) = Finset.univ :=
                Finset.filter_true_of_mem (fun k _ => k.isLt)
              have hus : ∀ j u, 0 ≤ usage b x j u := fun j u =>
                Finset.sum_nonneg (fun k _ => hS0 _ (hx k))
              have hcard : (Finset.univ.filter (fun k : Fin n => k.val + 1 = n)).card ≤ 1 := by
                rw [Finset.card_le_one]
                intro p hp q hq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
                exact Fin.ext (by omega)
              have hΨ0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 = n), h (usage b x (b k x) n) ≤ 0 :=
                Finset.sum_nonpos (fun k _ => hle0 _)
              have hΨ1 : -1 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 = n), h (usage b x (b k x) n) := by
                have := Finset.card_nsmul_le_sum (Finset.univ.filter (fun k : Fin n => k.val + 1 = n))
                  (fun k => h (usage b x (b k x) n)) (-1) (fun k _ => hge _ (hus _ _))
                simp only [nsmul_eq_mul] at this
                have hc : ((Finset.univ.filter (fun k : Fin n => k.val + 1 = n)).card : ℝ) ≤ 1 := by
                  exact_mod_cast hcard
                nlinarith
              have hΦx : Φ x n = (numOpened b x : ℝ) + C * (numBroken b x : ℝ) +
                  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 = n), h (usage b x (b k x) n) := by
                simp only [hΦ, h1, numOpened, numBroken]
              rw [hΦx]; constructor <;> linarith
            have hΦ0 : ∀ x, Φ x 0 = 0 := by
              intro x
              have e1 : (Finset.univ.filter (fun k : Fin n => k.val < 0)) = ∅ := by
                ext k; simp
              have e2 : (Finset.univ.filter (fun j : Fin n => 1 < usage b x j 0)) = ∅ := by
                ext j; norm_num [usage]
              have e3 : (Finset.univ.filter (fun k : Fin n => k.val + 1 = 0)) = ∅ := by
                ext k; simp
              simp only [hΦ, e1, e2, e3]; simp
            set f : ℕ → ℝ := fun u => ∑ x ∈ P, (∏ i, w (x i)) * Φ x u with hf
            have hstep : ∀ t : Fin n,
                g ≤ f (t.val + 1) - f t.val ∧
                ((∀ (y : Fin n → ℝ) (u : Fin n) (hu : 0 < u.val),
                  (b u y = b ⟨u.val - 1, by omega⟩ y ↔ usage b y (b ⟨u.val - 1, by omega⟩ y) u ≤ α)) →
                  f (t.val + 1) - f t.val ≤ g) := by
              intro t
              have hdiff : f (t.val + 1) - f t.val =
                  ∑ x ∈ P, (∏ i, w (x i)) * (Φ x (t.val + 1) - Φ x t.val) := by
                simp only [hf, ← Finset.sum_sub_distrib, mul_sub]
              rw [hdiff, B_LU S w hwsum n (fun y => Φ y (t.val + 1) - Φ y t.val) t]
              have hst := fun x (hx : x ∈ P) =>
                B_STEP S w C g α h (by linarith) hS0 hw hwsum hle0 hzero hg hH2 hH3 n b hb hob x
                  (by rw [Fintype.mem_piFinset] at hx; exact hx) t
              constructor
              · calc g = ∑ x ∈ P, (∏ i, w (x i)) * g := by rw [← Finset.sum_mul, hWsum, one_mul]
                  _ ≤ _ := Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hst x hx).1 (hW0 x))
              · intro hthr
                calc _ ≤ ∑ x ∈ P, (∏ i, w (x i)) * g :=
                      Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left ((hst x hx).2 hthr) (hW0 x))
                  _ = g := by rw [← Finset.sum_mul, hWsum, one_mul]
            have hf0 : f 0 = 0 := by simp only [hf, hΦ0, mul_zero, Finset.sum_const_zero]
            have htel : f n = ∑ t ∈ Finset.range n, (f (t + 1) - f t) := by
              rw [Finset.sum_range_sub, hf0, sub_zero]
            have hfn : f n = ∑ x ∈ P, (∏ i, w (x i)) * Φ x n := rfl
            constructor
            · have : (n : ℝ) * g ≤ f n := by
                rw [htel]
                have := Finset.sum_le_sum (s := Finset.range n) (f := fun _ => g)
                  (g := fun t => f (t + 1) - f t)
                  (fun t ht => (hstep ⟨t, Finset.mem_range.mp ht⟩).1)
                simpa using this
              rw [hcost]
              calc (n : ℝ) * g ≤ f n := this
                _ ≤ _ := by
                  rw [hfn]
                  exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hΦn x hx).1 (hW0 x))
            · intro hthr
              have : f n ≤ (n : ℝ) * g := by
                rw [htel]
                have := Finset.sum_le_sum (s := Finset.range n) (g := fun _ => g)
                  (f := fun t => f (t + 1) - f t)
                  (fun t ht => (hstep ⟨t, Finset.mem_range.mp ht⟩).2 hthr)
                simpa using this
              rw [hcost]
              calc _ ≤ ∑ x ∈ P, (∏ i, w (x i)) * (Φ x n + 1) :=
                    Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hΦn x hx).2 (hW0 x))
                _ = f n + 1 := by
                  rw [hfn]; simp only [mul_add, mul_one, Finset.sum_add_distrib, hWsum]
                _ ≤ _ := by linarith
          refine ⟨hPol, hOA, fun a ha hoa => ?_⟩
          have h1 := (KEY _ hPol hOA).2 hIff
          have h2 := (KEY a ha hoa).1
          linarith
