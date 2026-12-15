-- Prove2me | solution 1 for LocalDOvS.SUS.case_II
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:54:20.54086+00:00
-- url     : https://prove2.me/submissions/88dbda7f-16f0-4532-8d75-3dbf63881e85

import Mathlib
import Definitions.hex_d2.hex_59.Def_LocalDOvS_SUS_DiscConvex

open LocalDOvS.SUS

set_option maxHeartbeats 1000000 in
theorem sus_core (F : ℝ → ℝ) (P : ℝ → Prop) (g : ℕ → ℝ) (x0 s : ℝ) (hgdef : ∀ j : ℕ, g j = x0 + j * s)
    (hs : 0 < s) (M : ℕ) (hM : 3 ≤ M) (ε : ℝ) (hε : 0 < ε)
    (h3 : ∀ a b c, P a → P b → P c → a ≤ b → b ≤ c →
      (c - b) * (F b - F a) ≤ (b - a) * (F c - F b))
    (hg : ∀ j : ℕ, j < M → P (g j))
    (hsp : ∀ i : ℕ, i < M → ∀ j : ℕ, j < M → F (g i) - F (g j) ≤ (M:ℝ) / 20 * ε) :
    ∃ j < (M + 1) / 2, ∀ z, P z → x0 - s ≤ z → z ≤ x0 + M * s →
      F (g (2 * j)) ≤ F z + ε / 2 := by
  set B := (M:ℝ) / 20 * ε with hBdef
  have hM' : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hB : 0 ≤ B := by positivity
  obtain ⟨i, hi, himin⟩ := Finset.exists_min_image (Finset.range M) (fun j => F (g j))
    ⟨0, by simp; omega⟩
  simp only [Finset.mem_range] at hi himin
  have hdiff : ∀ a b : ℕ, a ≤ b → g b - g a = ((b:ℝ) - a) * s := by
    intro a b _; rw [hgdef, hgdef]; ring
  have hmono : ∀ a b : ℕ, a ≤ b → g a ≤ g b := by
    intro a b hab; rw [hgdef, hgdef]
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    linarith [mul_le_mul_of_nonneg_right this hs.le]
  -- Step A
  have hA : ∃ e < M, Even e ∧ ((M:ℝ) - 1) * (F (g e) - F (g i)) ≤ 2 * B := by
    rcases Nat.even_or_odd i with he | ho
    · exact ⟨i, hi, he, by simp; linarith⟩
    · have hi1 : 1 ≤ i := by obtain ⟨r, rfl⟩ := ho; omega
      by_cases hc : M - 1 ≤ 2 * i
      · refine ⟨i - 1, by omega, ?_, ?_⟩
        · obtain ⟨r, rfl⟩ := ho; exact ⟨r, by omega⟩
        · have key := h3 (g 0) (g (i-1)) (g i) (hg 0 (by omega)) (hg _ (by omega)) (hg i hi)
            (hmono _ _ (by omega)) (hmono _ _ (by omega))
          rw [hdiff (i-1) i (by omega), hdiff 0 (i-1) (by omega)] at key
          push_cast [Nat.cast_sub hi1] at key
          have k2 : F (g (i-1)) - F (g 0) ≤ ((i:ℝ) - 1) * (F (g i) - F (g (i-1))) := by
            refine le_of_mul_le_mul_left ?_ hs
            linarith
          have h0 := hsp 0 (by omega) i hi
          have hmi := himin (i-1) (by omega)
          have hc' : (M:ℝ) - 1 ≤ 2 * i := by
            have : M ≤ 2 * i + 1 := by omega
            have : (M:ℝ) ≤ 2 * i + 1 := by exact_mod_cast this
            linarith
          have hi' : (i:ℝ) * (F (g (i-1)) - F (g i)) ≤ B := by linarith
          linarith [mul_le_mul_of_nonneg_right hc' (sub_nonneg.2 hmi)]
      · refine ⟨i + 1, by omega, ?_, ?_⟩
        · obtain ⟨r, rfl⟩ := ho; exact ⟨r + 1, by omega⟩
        · have key := h3 (g i) (g (i+1)) (g (M-1)) (hg i hi) (hg _ (by omega)) (hg _ (by omega))
            (hmono _ _ (by omega)) (hmono _ _ (by omega))
          rw [hdiff i (i+1) (by omega), hdiff (i+1) (M-1) (by omega)] at key
          push_cast [Nat.cast_sub (by omega : 1 ≤ M)] at key
          have k2 : ((M:ℝ) - 1 - (i + 1)) * (F (g (i+1)) - F (g i)) ≤
              (F (g (M-1)) - F (g (i+1))) := by
            refine le_of_mul_le_mul_left ?_ hs
            linarith
          have h0 := hsp (M-1) (by omega) i hi
          have hmi := himin (i+1) (by omega)
          have hc' : (M:ℝ) - 1 ≤ 2 * ((M:ℝ) - 1 - i) := by
            have : 2 * i + 1 ≤ M := by omega
            have : (2 * i + 1 : ℝ) ≤ M := by exact_mod_cast this
            linarith
          have hi' : ((M:ℝ) - 1 - i) * (F (g (i+1)) - F (g i)) ≤ B := by linarith
          linarith [mul_le_mul_of_nonneg_right hc' (sub_nonneg.2 hmi)]
  -- Step B
  have hBz : ∀ z, P z → x0 - s ≤ z → z ≤ x0 + M * s → ((M:ℝ) - 2) * (F (g i) - F z) ≤ 2 * B := by
    intro z hz hz1 hz2
    have hm1 : -1 ≤ (z - x0) / s := by rw [le_div_iff₀ hs]; linarith
    have ht0 : 0 ≤ (z - x0) / s + 1 := by linarith
    set q := ⌊(z - x0) / s + 1⌋₊ with hqdef
    have hq1 : (q:ℝ) ≤ (z - x0) / s + 1 := Nat.floor_le ht0
    have hq2 : (z - x0) / s + 1 < q + 1 := Nat.lt_floor_add_one _
    have hzq1 : x0 + ((q:ℝ) - 1) * s ≤ z := by
      have : (q:ℝ) - 1 ≤ (z - x0) / s := by linarith
      rw [le_div_iff₀ hs] at this; linarith
    have hzq2 : z < x0 + (q:ℝ) * s := by
      have : (z - x0) / s < q := by linarith
      rw [div_lt_iff₀ hs] at this; linarith
    have hqM : q ≤ M + 1 := by
      have : (z - x0) / s ≤ M := by rw [div_le_iff₀ hs]; linarith
      have : (q:ℝ) ≤ M + 1 := by linarith
      exact_mod_cast this
    by_cases hc : M ≤ 2 * q
    · set k := min (q - 1) (M - 1) with hkdef
      have hk1 : 1 ≤ k := by omega
      have hkM : k < M := by omega
      have h2k : M ≤ 2 * k + 2 := by omega
      have hk : g k ≤ z ∧ z ≤ g k + s := by
        rcases le_total (q-1) (M-1) with h | h
        · have : k = q - 1 := min_eq_left h
          rw [this, hgdef]; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
          constructor <;> linarith
        · have : k = M - 1 := min_eq_right h
          have hqM' : M ≤ q := by omega
          have hqR : (M:ℝ) ≤ q := by exact_mod_cast hqM'
          rw [this, hgdef]; push_cast [Nat.cast_sub (by omega : 1 ≤ M)]
          constructor <;> linarith [mul_le_mul_of_nonneg_right hqR hs.le]
      have key := h3 (g 0) (g k) z (hg 0 (by omega)) (hg k hkM) hz
        (hmono _ _ (by omega)) hk.1
      rw [hdiff 0 k (by omega)] at key
      push_cast at key
      have h0 := hsp 0 (by omega) k hkM
      have e1 : (z - g k) * (F (g 0) - F (g k)) ≤ (z - g k) * B :=
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hk.1)
      have e2 : (z - g k) * B ≤ s * B := mul_le_mul_of_nonneg_right (by linarith) hB
      have kW : (k:ℝ) * (F (g k) - F z) ≤ B := by
        refine le_of_mul_le_mul_left ?_ hs
        have : s * ((k:ℝ) * (F (g k) - F z)) = (z - g k) * (F (g 0) - F (g k)) -
          ((z - g k) * (F (g k) - F (g 0)) + ((k:ℝ) - 0) * s * (F z - F (g k)))
          + 2 * ((z - g k) * (F (g k) - F (g 0))) := by ring
        linarith
      have hmi := himin k hkM
      have h2k' : (M:ℝ) - 2 ≤ 2 * k := by
        have : (M:ℝ) ≤ 2 * k + 2 := by exact_mod_cast h2k
        linarith
      by_cases hv : F (g i) - F z ≤ 0
      · linarith [mul_nonneg (by linarith : (0:ℝ) ≤ (M:ℝ) - 2) (by linarith : (0:ℝ) ≤ -(F (g i) - F z))]
      · push_neg at hv
        have a1 := mul_le_mul_of_nonneg_right h2k' hv.le
        have a2 := mul_le_mul_of_nonneg_left (by linarith : F (g i) - F z ≤ F (g k) - F z)
            (by positivity : (0:ℝ) ≤ 2 * k)
        linarith
    · push_neg at hc
      have hqlt : q < M := by omega
      have hgq : z ≤ g q ∧ g q ≤ z + s := by
        rw [hgdef]; constructor <;> linarith
      have key := h3 z (g q) (g (M-1)) hz (hg q hqlt) (hg _ (by omega)) hgq.1
        (hmono _ _ (by omega))
      rw [hdiff q (M-1) (by omega)] at key
      push_cast [Nat.cast_sub (by omega : 1 ≤ M)] at key
      have h0 := hsp (M-1) (by omega) q hqlt
      have e1 : (g q - z) * (F (g (M-1)) - F (g q)) ≤ (g q - z) * B :=
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hgq.1)
      have e2 : (g q - z) * B ≤ s * B := mul_le_mul_of_nonneg_right (by linarith) hB
      have kW : ((M:ℝ) - 1 - q) * (F (g q) - F z) ≤ B := by
        refine le_of_mul_le_mul_left ?_ hs
        have : s * (((M:ℝ) - 1 - q) * (F (g q) - F z)) = ((M:ℝ) - 1 - q) * s * (F (g q) - F z) := by ring
        linarith
      have hmi := himin q hqlt
      have h2k' : (M:ℝ) - 2 ≤ 2 * ((M:ℝ) - 1 - q) := by
        have : (2 * q : ℝ) ≤ M := by exact_mod_cast hc.le
        linarith
      have hpos : (0:ℝ) ≤ (M:ℝ) - 1 - q := by
        have : (q:ℝ) + 1 ≤ M := by exact_mod_cast hqlt
        linarith
      by_cases hv : F (g i) - F z ≤ 0
      · linarith [mul_nonneg (by linarith : (0:ℝ) ≤ (M:ℝ) - 2) (by linarith : (0:ℝ) ≤ -(F (g i) - F z))]
      · push_neg at hv
        have a1 := mul_le_mul_of_nonneg_right h2k' hv.le
        have a2 := mul_le_mul_of_nonneg_left (by linarith : F (g i) - F z ≤ F (g q) - F z)
            (by linarith : (0:ℝ) ≤ 2 * ((M:ℝ) - 1 - q))
        linarith
  obtain ⟨e, heM, ⟨r, hr⟩, hU⟩ := hA
  refine ⟨r, by omega, ?_⟩
  intro z hz hz1 hz2
  have hV := hBz z hz hz1 hz2
  have he : 2 * r = e := by omega
  rw [he]
  have hU' : 20 * (F (g e) - F (g i)) ≤ 3 * ε := by
    by_contra hcon
    push_neg at hcon
    linarith [mul_pos (by linarith : (0:ℝ) < (M:ℝ) - 1) (by linarith : (0:ℝ) < 20 * (F (g e) - F (g i)) - 3 * ε),
      mul_nonneg (by linarith : (0:ℝ) ≤ (M:ℝ) - 3) hε.le]
  have hV' : 10 * (F (g i) - F z) ≤ 3 * ε := by
    by_contra hcon
    push_neg at hcon
    linarith [mul_pos (by linarith : (0:ℝ) < (M:ℝ) - 2) (by linarith : (0:ℝ) < 10 * (F (g i) - F z) - 3 * ε),
      mul_nonneg (by linarith : (0:ℝ) ≤ (M:ℝ) - 3) hε.le]
  linarith

set_option maxHeartbeats 1000000 in
theorem sus_disc_three (N : ℕ) (f : ℕ → ℝ) (hf : DiscConvex N f) :
    ∀ a p q : ℕ, 1 ≤ a → a + p + q ≤ N →
      (q:ℝ) * (f (a + p) - f a) ≤ (p:ℝ) * (f (a + p + q) - f (a + p)) := by
  have dmono : ∀ k x : ℕ, 1 ≤ x → x + k + 1 ≤ N →
      f (x + 1) - f x ≤ f (x + k + 1) - f (x + k) := by
    intro k
    induction k with
    | zero => intro x _ _; simp
    | succ k ih =>
      intro x hx hxk
      have h1 := ih x hx (by omega)
      have h2 := hf (x + k + 1) (by omega) (by omega)
      have e : x + k + 1 - 1 = x + k := by omega
      rw [e] at h2
      have e2 : x + (k + 1) + 1 = x + k + 1 + 1 := by ring
      have e3 : x + (k + 1) = x + k + 1 := by ring
      rw [e2, e3]
      linarith
  have sumUp : ∀ p a : ℕ, 1 ≤ a → a + p + 1 ≤ N →
      f (a + p + 1) - f a ≤ ((p:ℝ) + 1) * (f (a + p + 1) - f (a + p)) := by
    intro p
    induction p with
    | zero => intro a _ _; simp
    | succ p ih =>
      intro a ha hap
      have h1 := ih a ha (by omega)
      have h2 := dmono 1 (a + p) (by omega) (by omega)
      have e2 : a + (p + 1) + 1 = a + p + 1 + 1 := by ring
      have e3 : a + (p + 1) = a + p + 1 := by ring
      rw [e2, e3]
      push_cast
      have e4 : a + p + 1 + 1 = a + p + 1 + 1 := rfl
      nlinarith
  have sumDown : ∀ q b : ℕ, 1 ≤ b → b + q ≤ N →
      (q:ℝ) * (f (b + 1) - f b) ≤ f (b + q) - f b := by
    intro q
    induction q with
    | zero => intro b _ _; simp
    | succ q ih =>
      intro b hb hbq
      have h1 := ih b hb (by omega)
      have h2 := dmono q b hb (by omega)
      have e3 : b + (q + 1) = b + q + 1 := by ring
      rw [e3]
      push_cast
      nlinarith
  intro a p q ha hN
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have h1 := sumUp p' a ha (by omega)
  have h2 := sumDown q (a + p' + 1) (by omega) (by omega)
  have h3 := dmono 1 (a + p') (by omega) (by omega)
  have e1 : a + (p' + 1) = a + p' + 1 := by ring
  rw [e1]
  push_cast
  have hq' : (0:ℝ) ≤ q := by positivity
  have hp' : (0:ℝ) ≤ p' := by positivity
  have e5 : a + p' + 1 + 1 = a + p' + 1 + 1 := rfl
  nlinarith [mul_le_mul_of_nonneg_left h1 hq', mul_le_mul_of_nonneg_left h3 hq',
    mul_le_mul_of_nonneg_left h3 hp', mul_le_mul_of_nonneg_left h2 hp', mul_nonneg hq' hp']

set_option maxHeartbeats 1000000 in
theorem solution (N : ℕ) (f : ℕ → ℝ) (hf : DiscConvex N f) (ε : ℝ) (hε : 0 < ε)
    (x₀ s M xL xU : ℕ) (hM : 3 ≤ M) (hs : 1 ≤ s)
    (hS : ∀ j < M, x₀ + j * s ∈ Finset.Icc 1 N)
    (hL : (x₀ : ℤ) - s ≤ xL) (hL' : xL ≤ x₀)
    (hU : x₀ + (M - 1) * s ≤ xU) (hU' : xU ≤ x₀ + (M - 1) * s + s)
    (hLU : 1 ≤ xL ∧ xU ≤ N)
    (hmin : ∃ z ∈ Finset.Icc xL xU, ∀ y ∈ Finset.Icc 1 N, f z ≤ f y)
    (hspread : ∀ i < M, ∀ j < M, f (x₀ + i * s) - f (x₀ + j * s) ≤ (M : ℝ) / 20 * ε) :
    ∃ j < (M + 1) / 2, ∀ y ∈ Finset.Icc 1 N, f (x₀ + j * (2 * s)) ≤ f y + ε / 2 := by
  have three := sus_disc_three N f hf
  set F : ℝ → ℝ := fun r => f ⌊r⌋₊ with hFdef
  have hF : ∀ n : ℕ, F n = f n := by intro n; simp [hFdef]
  set P : ℝ → Prop := fun r => ∃ n : ℕ, (n:ℝ) = r ∧ 1 ≤ n ∧ n ≤ N with hPdef
  have h3 : ∀ a b c, P a → P b → P c → a ≤ b → b ≤ c →
      (c - b) * (F b - F a) ≤ (b - a) * (F c - F b) := by
    rintro a b c ⟨n1, rfl, h11, h12⟩ ⟨n2, rfl, h21, h22⟩ ⟨n3, rfl, h31, h32⟩ hab hbc
    have hab' : n1 ≤ n2 := by exact_mod_cast hab
    have hbc' : n2 ≤ n3 := by exact_mod_cast hbc
    rw [hF, hF, hF]
    obtain ⟨p, rfl⟩ : ∃ p, n2 = n1 + p := ⟨n2 - n1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, n3 = n1 + p + q := ⟨n3 - (n1 + p), by omega⟩
    have := three n1 p q h11 (by omega)
    push_cast
    convert this using 2 <;> ring
  set g : ℕ → ℝ := fun j => ((x₀ + j * s : ℕ) : ℝ) with hgd
  have hgdef : ∀ j : ℕ, g j = (x₀:ℝ) + j * (s:ℝ) := by intro j; simp [hgd]
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨j, hj, hjz⟩ := sus_core F P g x₀ s hgdef hsR M hM ε hε h3
    (by intro j hj; have := hS j hj; simp only [Finset.mem_Icc] at this
        exact ⟨_, rfl, this.1, this.2⟩)
    (by intro i hi j hj; simp only [hgd, hF]; exact hspread i hi j hj)
  refine ⟨j, hj, ?_⟩
  obtain ⟨z, hz, hzmin⟩ := hmin
  simp only [Finset.mem_Icc] at hz
  intro y hy
  have := hjz z ⟨z, rfl, by omega, by omega⟩
    (by have : ((x₀:ℤ) - s : ℤ) ≤ z := by omega
        exact_mod_cast this)
    (by have : xU ≤ x₀ + M * s := by
          have : (M - 1) * s + s = M * s := by
            rcases M with _ | M
            · omega
            · simp [Nat.succ_mul]
          omega
        have : z ≤ x₀ + M * s := by omega
        exact_mod_cast this)
  simp only [hgd, hF] at this
  have e : x₀ + 2 * j * s = x₀ + j * (2 * s) := by ring
  rw [e] at this
  linarith [hzmin y hy]
