-- Prove2me | solution 1 for AutobidInapprox.nand_gadget_low_ext_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:43:53.321148+00:00
-- url     : https://prove2.me/submissions/7fa1834a-09c3-4c73-868d-d107176039fa

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

theorem nxl_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem nxl_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem nxl_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem nxl_sum4 {S : Type} [Fintype S] (f : S → ℝ) (j₁ j₂ j₃ j₄ : S) (h12 : j₁ ≠ j₂)
    (h13 : j₁ ≠ j₃) (h14 : j₁ ≠ j₄) (h23 : j₂ ≠ j₃) (h24 : j₂ ≠ j₄) (h34 : j₃ ≠ j₄) :
    ∑ j ∈ ({j₁, j₂, j₃, j₄} : Finset S), f j = f j₁ + f j₂ + f j₃ + f j₄ := by
  rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
  ring

theorem nxl_exists_other {N S : Type} [Fintype N] (x : N → S → ℝ) (j : S) (o : N)
    (hsum : ∑ i, x i j = 1) (hlt : x o j < 1) : ∃ i, i ≠ o ∧ x i j ≠ 0 := by
  by_contra hc
  push Not at hc
  rw [Finset.sum_eq_single o (fun i _ hi => hc i hi) (by simp)] at hsum
  linarith

/-- `o` wins all of an item on which every competing bid is at most `c` while `o` bids more than
`c / (1 - β)`. -/
theorem nxl_wins {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (β : ℝ) (m : N → ℝ)
    (x : N → S → ℝ) (o : N) (j : S) (c : ℝ) (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1)
    (htop : ∀ i j, 0 < x i j → ∀ i', (1 - β) * I.bid m i' j ≤ I.bid m i j)
    (hsum : ∑ i, x i j = 1) (hP : I.highestOther m o j ≤ c) (hb : c < (1 - β) * I.bid m o j) :
    x o j = 1 := by
  by_contra hne
  have hlt : x o j < 1 := lt_of_le_of_ne (hx o j).2 hne
  obtain ⟨i', hi', hxi'⟩ := nxl_exists_other x j o hsum hlt
  have hp := lt_of_le_of_ne (hx i' j).1 (Ne.symm hxi')
  have k := htop i' j hp o
  have kb := nxl_bid_le_ho I m hi' j
  linarith

theorem nxl_sum_le4 {S : Type} [Fintype S] (f : S → ℝ) (j₁ j₂ j₃ j₄ : S) (h12 : j₁ ≠ j₂)
    (h13 : j₁ ≠ j₃) (h14 : j₁ ≠ j₄) (h23 : j₂ ≠ j₃) (h24 : j₂ ≠ j₄) (h34 : j₃ ≠ j₄)
    (hrest : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ j₃ → j ≠ j₄ → f j ≤ 0) :
    ∑ j, f j ≤ f j₁ + f j₂ + f j₃ + f j₄ := by
  rw [← Finset.sum_sdiff (Finset.subset_univ ({j₁, j₂, j₃, j₄} : Finset S)),
    nxl_sum4 f j₁ j₂ j₃ j₄ h12 h13 h14 h23 h24 h34]
  have : ∑ j ∈ Finset.univ \ {j₁, j₂, j₃, j₄}, f j ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hj
    exact hrest j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
  linarith

end AutobidInapprox

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (o : N) (i₁ i₂ i₃ i₄ : S) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (v1 : I.val o i₁ = 1 / 2 + ε) (v2 : I.val o i₂ = 1 / 2 + ε) (v3 : I.val o i₃ = 1)
    (v4 : I.val o i₄ = 1 / (2 * I.M))
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβε : β * (1 + 2 * ε) < 2 * ε) (hM1 : 1 + ε ≤ I.M)
    (hMβ : 1 < (1 - β) * I.M)
    (hA : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2) < 1 + 2 * ε)
    (hB : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2 + (1 + 3 * ε) / (1 - β) ^ 2) < 2 + 2 * ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (v0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → j ≠ i₄ → x o j = 0 ∨ I.val o j = 0)
    (hP1 : I.highestOther m o i₁ ≤ (1 + ε) / (2 * I.M)) (hP2 : I.highestOther m o i₂ ≤ 1 / 2)
    (hP3u : (1 - β) ^ 2 * I.highestOther m o i₃ ≤ 1 + 3 * ε)
    (hP4 : 1 / 2 ≤ I.highestOther m o i₄) :
    (1 - β) * I.M ≤ m o := by
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hmo := (hm o).1
  have hMpos : 0 < I.M := by linarith
  have hβ1 : β < 1 := by
    by_contra hc; push Not at hc
    have : (1 - β) * I.M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hMpos.le
    linarith
  have h1β : 0 < 1 - β := by linarith
  by_contra hc
  push Not at hc
  have hmoM : m o ≠ I.M := by
    intro he; rw [he] at hc; nlinarith
  set P1 := I.highestOther m o i₁
  set P2 := I.highestOther m o i₂
  set P3 := I.highestOther m o i₃
  set P4 := I.highestOther m o i₄
  have hob : 1 / 2 < (1 - β) * (m o * (1 / 2 + ε)) := by
    have : (1 - β) * (1 / 2 + ε) ≤ (1 - β) * (m o * (1 / 2 + ε)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h1β.le
    nlinarith
  have hP1' : P1 ≤ 1 / 2 := by
    have : (1 + ε) / (2 * I.M) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hx1 : x o i₁ = 1 :=
    nxl_wins I β m x o i₁ (1 / 2) hx htop (hsum i₁) hP1' (by rw [bid, v1]; exact hob)
  have hx2 : x o i₂ = 1 :=
    nxl_wins I β m x o i₂ (1 / 2) hx htop (hsum i₂) hP2 (by rw [bid, v2]; exact hob)
  -- x o i₄ = 0
  have hx4 : x o i₄ = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne (hx o i₄).1 (Ne.symm hne)
    have hbo : 0 ≤ I.bid m o i₄ := by
      rw [bid, v4]; exact mul_nonneg (by linarith) (div_nonneg zero_le_one (by linarith))
    have hle : (1 - β) * P4 ≤ I.bid m o i₄ := by
      have : P4 ≤ I.bid m o i₄ / (1 - β) :=
        nxl_ho_le I m o i₄ (div_nonneg hbo h1β.le) (fun i'' _ => by
          rw [le_div_iff₀ h1β, mul_comm]; exact htop o i₄ hp i'')
      rwa [le_div_iff₀ h1β, mul_comm] at this
    rw [bid, v4] at hle
    have k1 : (1 - β) * (1 / 2) ≤ (1 - β) * P4 := mul_le_mul_of_nonneg_left hP4 h1β.le
    have : (1 - β) * (1 / 2) ≤ m o * (1 / (2 * I.M)) := le_trans k1 hle
    rw [show m o * (1 / (2 * I.M)) = m o / (2 * I.M) by ring, le_div_iff₀ (by linarith)] at this
    linarith
  -- maximal pacing of o
  have k := hpace o hmoM
  have hval : ∑ j, x o j * I.val o j = (1 / 2 + ε) + (1 / 2 + ε) + x o i₃ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂, i₃, i₄} : Finset S)),
      nxl_sum4 _ i₁ i₂ i₃ i₄ h12 h13 h14 h23 h24 h34, v1, v2, v3, v4, hx1, hx2, hx4]
    · ring
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases v0 j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 with e | e <;> rw [e] <;> ring
  have hpay : ∑ j, x o j * I.highestOther m o j ≤ P1 + P2 + x o i₃ * P3 := by
    have := nxl_sum_le4 (fun j => x o j * I.highestOther m o j) i₁ i₂ i₃ i₄ h12 h13 h14 h23 h24 h34
      (fun j a b c d => by
        by_cases hxj : x o j = 0
        · rw [hxj, zero_mul]
        have hp := lt_of_le_of_ne (hx o j).1 (Ne.symm hxj)
        apply mul_nonpos_of_nonneg_of_nonpos (hx o j).1
        apply nxl_ho_le I m o j le_rfl
        intro i' _
        have k := htop o j hp i'
        rw [bid, bid, (v0 j a b c d).resolve_left hxj, mul_zero] at k
        rw [bid]; nlinarith)
    rw [hx1, hx2, hx4, one_mul, one_mul, zero_mul, add_zero] at this
    exact this
  rw [hval] at k
  have hP3' : P3 ≤ (1 + 3 * ε) / (1 - β) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hx3 := hx o i₃
  set B := (1 + 3 * ε) / (1 - β) ^ 2
  set a := (1 + ε) / (2 * I.M)
  have kk : 1 + 2 * ε + x o i₃ ≤ (1 + β) * (a + 1 / 2 + x o i₃ * B) := by
    have e1 : x o i₃ * P3 ≤ x o i₃ * B := mul_le_mul_of_nonneg_left hP3' hx3.1
    have e2 : P1 + P2 + x o i₃ * P3 ≤ a + 1 / 2 + x o i₃ * B := by linarith
    have e3 := mul_le_mul_of_nonneg_left (le_trans hpay e2) (by linarith : (0:ℝ) ≤ 1 + β)
    linarith
  have hD : 1 + 2 * ε - (1 + β) * (a + 1 / 2) ≤ x o i₃ * ((1 + β) * B - 1) := by nlinarith
  by_cases hs : (1 + β) * B - 1 ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos hx3.1 hs
    linarith
  · push Not at hs
    have := mul_le_of_le_one_left hs.le hx3.2
    nlinarith
