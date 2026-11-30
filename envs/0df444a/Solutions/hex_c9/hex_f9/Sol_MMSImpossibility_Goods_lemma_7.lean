-- Prove2me | solution 1 for MMSImpossibility.Goods.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:06:55.579589+00:00
-- url     : https://prove2.me/submissions/13c6fac8-64c9-465a-9d74-289184dfc51f

import Mathlib
import Definitions.hex_43.hex_df.Def_MMSImpossibility_Goods_Setting
import Definitions.hex_45.hex_8a.Def_MMSImpossibility_Goods_Code
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance

open MMSImpossibility.Goods

namespace EA7

def isXb {k : ℕ} : Good k → Bool
  | .X _ => true
  | _ => false

def isYb {k : ℕ} : Good k → Bool
  | .Y _ => true
  | _ => false

theorem low_cases {k : ℕ} (g : Good k) (hg : IsLow g) :
    (∃ j, g = .X j) ∨ (∃ j, g = .Y j) ∨ (∃ h, g = .G h) := by
  cases g with
  | X j => exact Or.inl ⟨j, rfl⟩
  | Y j => exact Or.inr (Or.inl ⟨j, rfl⟩)
  | G h => exact Or.inr (Or.inr ⟨h, rfl⟩)
  | _ => exact absurd trivial hg

theorem wX_lo (k : ℕ) (j : Fin (2 * k)) : 6 * (k : ℝ) ^ 2 ≤ weight (Good.X j) := by
  simp only [weight, xw]; have : (0:ℝ) ≤ (j : ℝ) := by positivity
  have hk : (0:ℝ) ≤ k := by positivity
  nlinarith

theorem wX_hi (k : ℕ) (j : Fin (2 * k)) : weight (Good.X j) ≤ 8 * (k : ℝ) ^ 2 - k := by
  simp only [weight, xw]
  have hj : (j : ℝ) + 1 ≤ 2 * k := by exact_mod_cast j.isLt
  have hk : (0:ℝ) ≤ k := by positivity
  nlinarith

theorem wY_lo (k : ℕ) (j : Fin (2 * k)) : 9 * (k : ℝ) ^ 2 + k ≤ weight (Good.Y j) := by
  simp only [weight, Hw]; have := wX_hi k j; simp only [weight] at this; linarith

theorem wY_hi (k : ℕ) (j : Fin (2 * k)) : weight (Good.Y j) ≤ 11 * (k : ℝ) ^ 2 := by
  simp only [weight, Hw]; have := wX_lo k j; simp only [weight] at this; linarith

theorem w_pos {k : ℕ} (hk : 0 < k) (g : Good k) (hg : IsLow g) : 0 < weight g := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rcases low_cases g hg with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨h, rfl⟩
  · have := wX_lo k j; nlinarith
  · have := wY_lo k j; nlinarith
  · simp only [weight, Hw]; positivity

theorem xw_inj {k : ℕ} (hk : 0 < k) (i j : Fin (2 * k)) (h : xw k i = xw k j) : i = j := by
  simp only [xw] at h
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have : (i : ℝ) = j := by
    have := mul_left_cancel₀ hk'.ne' h; linarith
  exact Fin.ext (by exact_mod_cast this)

theorem main (k : ℕ) (hk : 0 < k) (B : Finset (Good k)) (hB : ∀ g ∈ B, IsLow g) :
    ∑ g ∈ B, weight g = Hw k ↔
      (∃ h, B = {Good.G h}) ∨ (∃ j, B = {Good.X j, Good.Y j}) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hpos : ∀ g ∈ B, 0 < weight g := fun g hg => w_pos hk g (hB g hg)
  have hpair : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → weight a + weight b ≤ ∑ g ∈ B, weight g := by
    intro a ha b hb hab
    have hsub : ({a, b} : Finset (Good k)) ⊆ B := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    rw [← Finset.sum_pair hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => (hpos x hx).le)
  constructor
  · intro hsum
    by_cases hG : ∃ h, Good.G h ∈ B
    · obtain ⟨h, hh⟩ := hG
      left; refine ⟨h, ?_⟩
      ext x; simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have := hpair _ hx _ hh hne
        have := hpos x hx
        simp only [weight] at *; linarith
      · rintro rfl; exact hh
    · push Not at hG
      -- split B into X-part and Y-part
      set BX := B.filter (fun g => isXb g = true)
      set BY := B.filter (fun g => isYb g = true)
      have hsplit : ∑ g ∈ B, weight g = ∑ g ∈ BX, weight g + ∑ g ∈ BY, weight g := by
        rw [← Finset.sum_union]
        · congr 1; ext x; simp only [BX, BY, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hx
            rcases low_cases x (hB x hx) with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨h, rfl⟩
            · exact Or.inl ⟨hx, rfl⟩
            · exact Or.inr ⟨hx, rfl⟩
            · exact absurd hx (hG h)
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · rw [Finset.disjoint_left]; intro x hx hy
          simp only [BX, BY, Finset.mem_filter] at hx hy
          cases x <;> simp [isXb, isYb] at hx hy
      have hXlo : (BX.card : ℝ) * (6 * (k:ℝ)^2) ≤ ∑ g ∈ BX, weight g := by
        rw [← nsmul_eq_mul]
        apply Finset.card_nsmul_le_sum
        intro x hx; simp only [BX, Finset.mem_filter] at hx
        cases x <;> simp [isXb] at hx
        exact wX_lo k _
      have hXhi : ∑ g ∈ BX, weight g ≤ (BX.card : ℝ) * (8 * (k:ℝ)^2 - k) := by
        rw [← nsmul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro x hx; simp only [BX, Finset.mem_filter] at hx
        cases x <;> simp [isXb] at hx
        exact wX_hi k _
      have hYlo : (BY.card : ℝ) * (9 * (k:ℝ)^2 + k) ≤ ∑ g ∈ BY, weight g := by
        rw [← nsmul_eq_mul]
        apply Finset.card_nsmul_le_sum
        intro x hx; simp only [BY, Finset.mem_filter] at hx
        cases x <;> simp [isYb] at hx
        exact wY_lo k _
      have hBXnn : 0 ≤ ∑ g ∈ BX, weight g :=
        Finset.sum_nonneg fun x hx => (hpos x (Finset.mem_filter.1 hx).1).le
      have hH : Hw k = 17 * (k:ℝ)^2 := rfl
      rcases Nat.lt_or_ge BY.card 2 with hY2 | hY2
      · interval_cases hc : BY.card
        · -- no Y
          have hBY0 : ∑ g ∈ BY, weight g = 0 := by
            rw [Finset.card_eq_zero] at hc; rw [hc]; simp
          exfalso
          rcases Nat.lt_or_ge BX.card 3 with hX3 | hX3
          · have : (BX.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : BX.card ≤ 2)
            nlinarith
          · have : (3 : ℝ) ≤ BX.card := by exact_mod_cast hX3
            nlinarith
        · -- one Y
          obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hc
          have hyB : y ∈ BY := by rw [hy]; simp
          have hyB' := (Finset.mem_filter.1 hyB)
          obtain ⟨j, rfl⟩ : ∃ j, y = Good.Y j := by
            cases y <;> simp [isYb] at hyB'; exact ⟨_, rfl⟩
          have hBYs : ∑ g ∈ BY, weight g = Hw k - xw k j := by rw [hy]; simp [weight]
          have hXs : ∑ g ∈ BX, weight g = xw k j := by linarith
          have hxj := wX_hi k j; have hxj' := wX_lo k j
          simp only [weight] at hxj hxj'
          rcases Nat.lt_or_ge BX.card 2 with hX2 | hX2
          · interval_cases hc2 : BX.card
            · exfalso; rw [Finset.card_eq_zero] at hc2; rw [hc2] at hXs; simp at hXs
              nlinarith
            · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc2
              have hxB : x ∈ BX := by rw [hx]; simp
              have hxB' := (Finset.mem_filter.1 hxB)
              obtain ⟨i, rfl⟩ : ∃ i, x = Good.X i := by
                cases x <;> simp [isXb] at hxB'; exact ⟨_, rfl⟩
              rw [hx] at hXs; simp only [Finset.sum_singleton, weight] at hXs
              have hij := xw_inj hk _ _ hXs
              subst hij
              right; refine ⟨i, ?_⟩
              ext g; constructor
              · intro hg
                rcases low_cases g (hB g hg) with ⟨j', rfl⟩ | ⟨j', rfl⟩ | ⟨h, rfl⟩
                · have : Good.X j' ∈ BX := Finset.mem_filter.2 ⟨hg, rfl⟩
                  rw [hx] at this; simp at this; simp [this]
                · have : Good.Y j' ∈ BY := Finset.mem_filter.2 ⟨hg, rfl⟩
                  rw [hy] at this; simp at this; simp [this]
                · exact absurd hg (hG h)
              · intro hg; simp at hg
                rcases hg with rfl | rfl
                · exact hxB'.1
                · exact hyB'.1
          · exfalso
            have : (2 : ℝ) ≤ BX.card := by exact_mod_cast hX2
            nlinarith
      · exfalso
        have : (2 : ℝ) ≤ BY.card := by exact_mod_cast hY2
        nlinarith
  · rintro (⟨h, rfl⟩ | ⟨j, rfl⟩)
    · simp [weight]
    · rw [Finset.sum_pair (by simp)]; simp only [weight]; ring

end EA7

theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) (B : Finset (Good (kOf n)))
    (hB : ∀ g ∈ B, IsLow g) :
    ∑ g ∈ B, weight g = Hw (kOf n) ↔
      (∃ h, B = {Good.G h}) ∨ (∃ j, B = {Good.X j, Good.Y j}) := by
  have hclog : 16 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 hn
    rwa [Nat.clog_pow 2 16 (by norm_num)] at this
  exact EA7.main (kOf n) (by unfold kOf; omega) B hB
