-- Prove2me | solution 1 for FoundationsML.MultiClass.deep_boosting_objectives_within_constant_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:40:16.876694+00:00
-- url     : https://prove2.me/submissions/8a02cfca-0179-4ee6-aca9-14231d17faa5

import Mathlib

open Finset in
theorem solution {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {m N : ℕ}
    (x : Fin m → X) (y : Fin m → L) (h : Fin N → X → L → ℝ) (Λ : Fin N → ℝ)
    (Φ : ℝ → ℝ) (hΦ0 : ∀ u, 0 ≤ Φ u) :
    let g : (Fin N → ℝ) → Fin m → L → ℝ := fun α i l => ∑ j, α j * (h j (x i) (y i) - h j (x i) l)
    let Fmax : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty (fun l => Φ (1 - g α i l))) +
        ∑ j, Λ j * α j
    let Fsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      ∑ l ∈ univ.erase (y i), Φ (1 - g α i l)) + ∑ j, Λ j * α j
    (∀ α, 0 ≤ ∑ j, Λ j * α j → Fmax α ≤ Fsum α ∧ Fsum α ≤ ((Fintype.card L : ℝ) - 1) * Fmax α) ∧
    (∀ Φ₁ Φ₂ : ℝ → ℝ, Monotone Φ₁ → ConcaveOn ℝ (Set.Ici 0) Φ₁ → 0 ≤ Φ₁ 0 →
      (∀ u, 0 ≤ Φ₂ u) → (∀ u, Φ u = Φ₁ (Φ₂ u)) →
      let Fcompsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
        Φ₁ (∑ l ∈ univ.erase (y i), Φ₂ (1 - g α i l))) + ∑ j, Λ j * α j
      ∀ α, 0 ≤ ∑ j, Λ j * α j → Fmax α ≤ Fcompsum α ∧
        Fcompsum α ≤ ((Fintype.card L : ℝ) - 1) * Fmax α) := by
  intro g Fmax Fsum
  have hne : ∀ i, (univ.erase (y i)).Nonempty := fun i => univ_nontrivial.erase_nonempty
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have hcardL : 2 ≤ Fintype.card L := Fintype.one_lt_card
  have hcard : ∀ i, ((univ.erase (y i)).card : ℝ) = (Fintype.card L : ℝ) - 1 := by
    intro i
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega)]
    simp
  have hc1 : (1 : ℝ) ≤ (Fintype.card L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card L := by exact_mod_cast hcardL
    linarith
  -- sup' ≤ sum and sum ≤ card * sup' for nonnegative families
  have hsup_le_sum : ∀ i (B : L → ℝ), (∀ l, 0 ≤ B l) →
      (univ.erase (y i)).sup' (hne i) B ≤ ∑ l ∈ univ.erase (y i), B l := by
    intro i B hB
    obtain ⟨l0, hl0, he⟩ := exists_mem_eq_sup' (hne i) B
    rw [he]
    exact single_le_sum (fun l _ => hB l) hl0
  have hsum_le : ∀ i (B : L → ℝ), ∑ l ∈ univ.erase (y i), B l ≤
      ((Fintype.card L : ℝ) - 1) * (univ.erase (y i)).sup' (hne i) B := by
    intro i B
    have := sum_le_card_nsmul (univ.erase (y i)) B ((univ.erase (y i)).sup' (hne i) B)
      (fun l hl => le_sup' B hl)
    rw [nsmul_eq_mul, hcard i] at this
    exact this
  have hsupnn : ∀ α i, 0 ≤ (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g α i l)) := by
    intro α i
    obtain ⟨l0, hl0, he⟩ := exists_mem_eq_sup' (hne i) (fun l => Φ (1 - g α i l))
    rw [he]; exact hΦ0 _
  refine ⟨fun α hR => ⟨?_, ?_⟩, ?_⟩
  · simp only [Fmax, Fsum]
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ hm0
    exact sum_le_sum fun i _ => hsup_le_sum i _ (fun l => hΦ0 _)
  · simp only [Fmax, Fsum]
    have h1 : ∑ i, ∑ l ∈ univ.erase (y i), Φ (1 - g α i l) ≤
        ((Fintype.card L : ℝ) - 1) * ∑ i,
          (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g α i l)) := by
      rw [mul_sum]; exact sum_le_sum fun i _ => hsum_le i _
    have h2 : (1 / (m : ℝ)) * ∑ i, ∑ l ∈ univ.erase (y i), Φ (1 - g α i l) ≤
        ((Fintype.card L : ℝ) - 1) * ((1 / (m : ℝ)) * ∑ i,
          (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g α i l))) := by
      have := mul_le_mul_of_nonneg_left h1 hm0
      linarith [this]
    nlinarith [h2, hR, hc1]
  · intro Φ₁ Φ₂ hmono hconc h10 hΦ₂ hΦ Fcompsum α hR
    -- scaling inequality from concavity
    have hscale : ∀ t u : ℝ, 1 ≤ t → 0 ≤ u → Φ₁ (t * u) ≤ t * Φ₁ u := by
      intro t u ht hu
      have ht0 : 0 < t := by linarith
      have key := hconc.2 (show t * u ∈ Set.Ici (0 : ℝ) from mul_nonneg ht0.le hu)
        (Set.mem_Ici.2 (le_refl (0:ℝ))) (show 0 ≤ 1 / t by positivity)
        (show 0 ≤ 1 - 1 / t by rw [sub_nonneg, div_le_one ht0]; exact ht)
        (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero] at key
      have e : 1 / t * (t * u) = u := by field_simp
      rw [e] at key
      have : 1 / t * Φ₁ (t * u) ≤ Φ₁ u := by
        have : 0 ≤ (1 - 1 / t) * Φ₁ 0 :=
          mul_nonneg (by rw [sub_nonneg, div_le_one ht0]; exact ht) h10
        linarith
      have := mul_le_mul_of_nonneg_left this ht0.le
      rw [← mul_assoc, mul_one_div_cancel ht0.ne', one_mul] at this
      exact this
    have hper : ∀ i, Φ₁ (∑ l ∈ univ.erase (y i), Φ₂ (1 - g α i l)) ≤
        ((Fintype.card L : ℝ) - 1) * (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g α i l)) := by
      intro i
      obtain ⟨l0, hl0, he⟩ := exists_mem_eq_sup' (hne i) (fun l => Φ₂ (1 - g α i l))
      have hs := hsum_le i (fun l => Φ₂ (1 - g α i l))
      rw [he] at hs
      calc Φ₁ (∑ l ∈ univ.erase (y i), Φ₂ (1 - g α i l))
          ≤ Φ₁ (((Fintype.card L : ℝ) - 1) * Φ₂ (1 - g α i l0)) := hmono hs
        _ ≤ ((Fintype.card L : ℝ) - 1) * Φ₁ (Φ₂ (1 - g α i l0)) := hscale _ _ hc1 (hΦ₂ _)
        _ ≤ ((Fintype.card L : ℝ) - 1) * (univ.erase (y i)).sup' (hne i)
              (fun l => Φ (1 - g α i l)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [← hΦ]
          exact le_sup' (fun l => Φ (1 - g α i l)) hl0
    have hlow : ∀ i, (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g α i l)) ≤
        Φ₁ (∑ l ∈ univ.erase (y i), Φ₂ (1 - g α i l)) := by
      intro i
      apply sup'_le
      intro l hl
      rw [hΦ]
      exact hmono (single_le_sum (f := fun l => Φ₂ (1 - g α i l)) (fun l _ => hΦ₂ _) hl)
    constructor
    · simp only [Fmax, Fcompsum]
      refine add_le_add ?_ le_rfl
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hlow i) hm0
    · simp only [Fmax, Fcompsum]
      have h1 : ∑ i, Φ₁ (∑ l ∈ univ.erase (y i), Φ₂ (1 - g α i l)) ≤
          ((Fintype.card L : ℝ) - 1) * ∑ i,
            (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g α i l)) := by
        rw [mul_sum]; exact sum_le_sum fun i _ => hper i
      have h2 := mul_le_mul_of_nonneg_left h1 hm0
      nlinarith [h2, hR, hc1]
