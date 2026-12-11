-- Prove2me | solution 1 for QWildMatch.block_partition
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T20:23:32.766906+00:00
-- url     : https://prove2.me/submissions/c47f249c-4be0-4d5e-9ac1-0716f4d596d8

import Mathlib
import Definitions.hex_17.hex_c6.Def_QWildMatch_J

open QWildMatch

namespace QWildMatch

/-- The block facts of §6.1, Zhao et al., STOC 2027 submission (file sha256 9e87a9dd…), p.8: there are
`N_B = ⌈(n + 1)/L⌉` blocks, each of the `n + 1` starts lies in exactly one block, each block has at most
`L` starts, and `|J_b| ≤ L + ℓ`.

**Formalization Note** `ℓ` is an arbitrary natural number here; the page's `ℓ = m + r₊` is one
instance. `|J_b| ≤ L + ℓ` holds for every `b`, and for `b ≥ N_B` the block is empty. -/
theorem block_partition (n L l : ℕ) (hL : 1 ≤ L) :
    NB n L = ⌈((n : ℝ) + 1) / (L : ℝ)⌉₊ ∧
    (∀ s : ℕ, s ≤ n → ∃! b : ℕ, b < NB n L ∧ s ∈ I n L b) ∧
    (∀ b : ℕ, (I n L b).card ≤ L) ∧
    (∀ b : ℕ, (J n L l b).card ≤ L + l) := by
  have hLpos : 0 < L := hL
  have hL0 : (0:ℝ) < (L:ℝ) := by exact_mod_cast hLpos
  have hpos : 0 < (n + L) / L := Nat.div_pos (by omega) hLpos
  have hne : (n + L) / L ≠ 0 := ne_of_gt hpos
  have hmod : (n+L) % L < L := Nat.mod_lt _ hLpos
  have hdm : L * ((n+L)/L) + (n+L) % L = n + L := Nat.div_add_mod _ _
  have hk1 : ((n+L)/L - 1) * L < n + 1 := by
    have h3 : ((n+L)/L - 1) * L = L * ((n+L)/L) - L := by
      have e1 : ((n+L)/L - 1) * L = ((n+L)/L) * L - 1 * L := Nat.sub_mul _ _ _
      rw [e1]; simp [mul_comm]
    have h4 : ((n+L)/L) * L = L * ((n+L)/L) := by ring
    omega
  have hk2 : n + 1 ≤ ((n+L)/L) * L := by
    have h4 : ((n+L)/L) * L = L * ((n+L)/L) := by ring
    omega
  have hNB : NB n L = ⌈((n : ℝ) + 1) / (L : ℝ)⌉₊ := by
    unfold NB
    symm
    rw [Nat.ceil_eq_iff hne]
    constructor
    · have keyR : (((n+L)/L - 1 : ℕ) : ℝ) * (L:ℝ) < (n:ℝ) + 1 := by
        exact_mod_cast hk1
      rw [lt_div_iff₀ hL0]
      linarith [keyR]
    · have keyR : (n:ℝ) + 1 ≤ (((n+L)/L : ℕ) : ℝ) * (L:ℝ) := by
        exact_mod_cast hk2
      rw [div_le_iff₀ hL0]
      linarith [keyR]
  refine ⟨hNB, ?_, ?_, ?_⟩
  · -- unique block
    intro s hs
    use s / L
    constructor
    · constructor
      · -- s/L < NB = (n+L)/L
        unfold NB
        have h1 : s / L ≤ n / L := Nat.div_le_div_right hs
        have hdmn : L * (n / L) + n % L = n := Nat.div_add_mod n L
        have hdm2 : L * ((n+L)/L) + (n+L) % L = n + L := Nat.div_add_mod _ _
        have hmodn : n % L < L := Nat.mod_lt _ hLpos
        have hmod2 : (n+L) % L < L := Nat.mod_lt _ hLpos
        have hsL : L * (s / L) = (s / L) * L := by ring
        have hnL : L * (n / L) = (n / L) * L := by ring
        have hNL : L * ((n+L)/L) = ((n+L)/L) * L := by ring
        -- bound via: L*(s/L) ≤ s ≤ n < L*((n+L)/L)+L ... use div_lt_iff
        by_contra hcon
        push_neg at hcon
        have hle : ((n+L)/L) ≤ s / L := hcon
        have hmul1 : ((n+L)/L) * L ≤ (s / L) * L := Nat.mul_le_mul_right L hle
        have hmul2 : (s / L) * L ≤ s := Nat.div_mul_le_self s L
        have hmul3 : ((n+L)/L) * L ≥ n + 1 := hk2
        omega
      · -- s ∈ I n L (s/L)
        unfold I
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · exact Nat.div_mul_le_self s L
        · have h := Nat.mod_lt s hLpos
          have hdm2 : L * (s / L) + s % L = s := Nat.div_add_mod s L
          have e : (s / L + 1) * L = L * (s / L) + L := by ring
          omega
    · -- uniqueness
      intro b hb
      have hmem : s ∈ I n L b := hb.2
      unfold I at hmem
      rw [Finset.mem_filter] at hmem
      have h1 : b * L ≤ s := hmem.2.1
      have h2 : s < (b + 1) * L := hmem.2.2
      have h3 : s / L = b := by
        have hdm2 : L * (s / L) + s % L = s := Nat.div_add_mod s L
        have hmod2 : s % L < L := Nat.mod_lt _ hLpos
        have eb : (b + 1) * L = b * L + L := by ring
        have es : L * (s / L) = (s / L) * L := by ring
        -- b*L ≤ s < (b+1)*L and L*(s/L) ≤ s < L*(s/L)+L  ⇒  b ≤ s/L and s/L < b+1
        have hle1 : b ≤ s / L := by
          by_contra hc; push_neg at hc
          have hm1 : (s / L + 1) * L ≤ b * L := Nat.mul_le_mul_right L hc
          have hm2 : s < (s / L + 1) * L := by
            have hdm3 : L * (s / L) + s % L = s := Nat.div_add_mod s L
            have hmod3 : s % L < L := Nat.mod_lt _ hLpos
            have ee : (s / L + 1) * L = L * (s / L) + L := by ring
            omega
          omega
        have hlt1 : s / L < b + 1 := by
          by_contra hc; push_neg at hc
          have hmul : (b + 1) * L ≤ (s / L) * L := Nat.mul_le_mul_right L hc
          have hle2 : (s / L) * L ≤ s := Nat.div_mul_le_self s L
          omega
        omega
      exact h3.symm
  · intro b
    -- I b ⊆ Ico (b*L) ((b+1)*L) within range, card ≤ L
    have hsub : I n L b ⊆ Finset.Ico (b * L) ((b + 1) * L) := by
      intro s hs
      unfold I at hs
      rw [Finset.mem_filter] at hs
      rw [Finset.mem_Ico]
      exact ⟨hs.2.1, hs.2.2⟩
    calc (I n L b).card ≤ (Finset.Ico (b * L) ((b + 1) * L)).card := Finset.card_le_card hsub
      _ = L := by
        have e : (b + 1) * L = b * L + L := by ring
        rw [Nat.card_Ico]
        omega
  · intro b
    -- J b embeds via Fin.val into Ico (b*L) ((b+1)*L + l) ∩ range n
    have hsub : (J n L l b).card ≤ ((Finset.Ico (b * L) ((b + 1) * L + l)).card) := by
      -- map via subtype val embedding: card J = card (val '' J) ≤ card Ico
      have hinj : Function.Injective (fun x : Fin n => (x : ℕ)) := fun a b h => Fin.ext h
      have hcard : (J n L l b).card = ((J n L l b).image (fun x : Fin n => (x : ℕ))).card := by
        rw [Finset.card_image_of_injOn hinj.injOn]
      rw [hcard]
      apply Finset.card_le_card
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      unfold J at hx
      rw [Finset.mem_filter] at hx
      obtain ⟨s, hsI, hs1, hs2⟩ := hx.2
      unfold I at hsI
      rw [Finset.mem_filter] at hsI
      rw [Finset.mem_Ico]
      constructor
      · calc b * L ≤ s := hsI.2.1
          _ ≤ (x : ℕ) := hs1
      · have hlt : s < (b + 1) * L := hsI.2.2
        have e : (b + 1) * L = b * L + L := by ring
        omega
    calc (J n L l b).card ≤ (Finset.Ico (b * L) ((b + 1) * L + l)).card := hsub
      _ = L + l := by
        have e : (b + 1) * L = b * L + L := by ring
        rw [Nat.card_Ico]
        omega

end QWildMatch

theorem solution (n L l : ℕ) (hL : 1 ≤ L) :
    NB n L = ⌈((n : ℝ) + 1) / (L : ℝ)⌉₊ ∧
    (∀ s : ℕ, s ≤ n → ∃! b : ℕ, b < NB n L ∧ s ∈ I n L b) ∧
    (∀ b : ℕ, (I n L b).card ≤ L) ∧
    (∀ b : ℕ, (J n L l b).card ≤ L + l) :=
  QWildMatch.block_partition n L l hL
