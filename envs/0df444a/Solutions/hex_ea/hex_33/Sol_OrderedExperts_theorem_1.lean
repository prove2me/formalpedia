-- Prove2me | solution 1 for OrderedExperts.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:11:00.7368+00:00
-- url     : https://prove2.me/submissions/21196d14-a349-413b-b1d8-b3aeed22e8a9

import Definitions.hex_19.hex_1f.Def_OrderedExperts_est
import Definitions.hex_c0.hex_46.Def_OrderedExperts_kappa
import Definitions.hex_13.hex_2f.Def_OrderedExperts_IsFloored
import Theorems.hex_07.hex_09.Thm_OrderedExperts_lemma_1
import Theorems.hex_52.hex_06.Thm_OrderedExperts_lemma_2
import Theorems.hex_01.hex_ee.Thm_OrderedExperts_lemma_3
import Theorems.hex_56.hex_cc.Thm_OrderedExperts_lemma_4
import Theorems.hex_9b.hex_19.Thm_OrderedExperts_lemma_5
import Theorems.hex_c6.hex_90.Thm_OrderedExperts_lemma_9
open Finset OrderedExperts

lemma oet1_tele (M : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Ico 1 (n + 1), (M (a + 1) - M a) = M (n + 1) - M 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_Ico_succ_top (by omega), ih]; ring

lemma oet1_flow (m : ℕ) (π g : ℕ → ℝ) (hπ : ∀ r ∈ Icc 1 m, 0 < π r) (j : ℕ)
    (hj : j ∈ Icc 1 m) :
    g j = ∑ a ∈ Icc 1 m, OrderedExperts.phi π j 0 a * g a +
      ∑ a ∈ Icc 1 m, ∑ b ∈ Ioc a m, OrderedExperts.phi π j a b * (g b - g a) := by
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
  set S : ℕ → ℝ := fun a => ∑ r ∈ Icc a j, π r with hS
  set G : ℕ → ℝ := fun a => ∑ r ∈ Icc a j, π r * g r with hG
  set M : ℕ → ℝ := fun a => G a / S a with hM
  have hSpos : ∀ a, 1 ≤ a → a ≤ j → 0 < S a := fun a ha1 haj =>
    Finset.sum_pos (fun r hr => hπ r (by simp at hr ⊢; omega)) ⟨a, by simp; omega⟩
  have hSstep : ∀ a, a ≤ j → S a = π a + S (a + 1) := by
    intro a haj; simp only [hS]; rw [← Finset.insert_Icc_add_one_left_eq_Icc haj, sum_insert (by simp)]
  have hGstep : ∀ a, a ≤ j → G a = π a * g a + G (a + 1) := by
    intro a haj; simp only [hG]; rw [← Finset.insert_Icc_add_one_left_eq_Icc haj, sum_insert (by simp)]
  have hanc : ∑ a ∈ Icc 1 m, OrderedExperts.phi π j 0 a * g a = M 1 := by
    have h1 : ∀ a ∈ Icc 1 m, OrderedExperts.phi π j 0 a * g a =
        if a ≤ j then π a * g a / S 1 else 0 := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      unfold OrderedExperts.phi
      by_cases haj : a ≤ j
      · simp [ha1, haj, OrderedExperts.massCC, hS]; ring
      · simp [haj]
    rw [sum_congr rfl h1, ← sum_filter]
    have hf : (Icc 1 m).filter (fun a => a ≤ j) = Icc 1 j := by
      ext a; simp; omega
    rw [hf, ← sum_div]
  have hint : ∀ a ∈ Icc 1 m, ∑ b ∈ Ioc a m, OrderedExperts.phi π j a b * (g b - g a) =
      if a < j then M (a + 1) - M a else 0 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hOC : OrderedExperts.massOC π a j = S (a + 1) := by
      simp only [OrderedExperts.massOC, hS]; congr 1; ext r; simp
    have hphi : ∀ b ∈ Ioc a m, OrderedExperts.phi π j a b * (g b - g a) =
        if b ≤ j then π a * π b / (S a * S (a + 1)) * (g b - g a) else 0 := by
      intro b hb
      have hab : a < b := (Finset.mem_Ioc.mp hb).1
      unfold OrderedExperts.phi
      have ha0 : a ≠ 0 := by omega
      by_cases hbj : b ≤ j
      · simp [ha0, ha1, hab, hbj, hOC, OrderedExperts.massCC, hS]
      · simp [ha0, hbj]
    rw [sum_congr rfl hphi, ← sum_filter]
    by_cases haj : a < j
    · have hf : (Ioc a m).filter (fun b => b ≤ j) = Icc (a + 1) j := by
        ext b; simp; omega
      rw [hf, if_pos haj]
      have hsum : ∑ b ∈ Icc (a + 1) j, π a * π b / (S a * S (a + 1)) * (g b - g a) =
          π a / (S a * S (a + 1)) * (G (a + 1) - g a * S (a + 1)) := by
        simp only [hG, hS, mul_sum]
        rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl; intro b _; ring
      rw [hsum]
      have h1 := hSpos (a + 1) (by omega) (by omega)
      have h0 := hSpos a ha1 haj.le
      simp only [hM]
      rw [hSstep a haj.le, hGstep a haj.le] at *
      field_simp
      ring
    · rw [if_neg haj]
      apply sum_eq_zero
      intro b hb; simp at hb; omega
  rw [hanc, sum_congr rfl hint, ← sum_filter]
  have hf : (Icc 1 m).filter (fun a => a < j) = Ico 1 j := by
    ext a; simp; omega
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [hf, oet1_tele]
  have hMj : M (n + 1) = g (n + 1) := by
    have hp := hπ (n + 1) hj
    simp only [hM, hG, hS, Icc_self, sum_singleton]
    field_simp
  rw [hMj]; ring

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ξ : ℝ) (π g : ℕ → ℝ), OrderedExperts.IsFloored m ξ π →
      (∀ j ∈ Icc 1 m, 0 ≤ g j ∧ g j ≤ 1) → ∑ j ∈ Icc 2 m, |g j - g (j - 1)| ≤ 1 →
      ((∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, 0 ≤ π a * OrderedExperts.kappa m ξ π a b) ∧
          ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, π a * OrderedExperts.kappa m ξ π a b = 1) ∧
      ((∀ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, π a * OrderedExperts.kappa m ξ π a b = π a) ∧
          (∀ b ∈ Icc 1 m, ∑ a ∈ Icc 1 m, π a * OrderedExperts.kappa m ξ π a b = π b)) ∧
      (∀ j ∈ Icc 1 m,
          ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m,
            π a * OrderedExperts.kappa m ξ π a b * OrderedExperts.est m ξ π g a b j = g j) ∧
      (∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m,
          π a * OrderedExperts.kappa m ξ π a b *
            ∑ j ∈ Icc 1 m, π j * OrderedExperts.est m ξ π g a b j ^ 2 ≤
        C * OrderedExperts.bigLambda m ξ ^ 2) ∧
      (∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, ∀ j ∈ Icc 1 m,
          π j * |OrderedExperts.est m ξ π g a b j| ≤ 3 * OrderedExperts.bigLambda m ξ) ∧
      (MonotoneOn g (Icc 1 m : Set ℕ) →
          ∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, ∀ j ∈ Icc 1 m,
            0 ≤ OrderedExperts.est m ξ π g a b j) := by
  obtain ⟨C4, hC4, h4⟩ := lemma_4
  obtain ⟨C5, hC5, h5⟩ := lemma_5
  refine ⟨8 * C4 * C5, by positivity, ?_⟩
  intro m ξ π g hfl hg hTV
  obtain ⟨hξ, hξ1, hfloor, hsum⟩ := hfl
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hsum
    · exact h
  have hπ : ∀ r ∈ Icc 1 m, 0 < π r := fun r hr =>
    lt_of_lt_of_le (div_pos hξ (by exact_mod_cast hm)) (hfloor r hr)
  have hΛ : 1 ≤ bigLambda m ξ := by
    unfold bigLambda
    have : 0 ≤ Real.log (m / ξ) := Real.log_nonneg (by
      rw [le_div_iff₀ hξ]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith)
    linarith
  have hCC : ∀ a b, 1 ≤ a → a ≤ b → b ≤ m → 0 < massCC π a b := fun a b ha hab hb =>
    sum_pos (fun r hr => hπ r (by simp at hr ⊢; omega)) ⟨a, by simp; omega⟩
  have hOC : ∀ a b, a < b → b ≤ m → 0 < massOC π a b := fun a b hab hb =>
    sum_pos (fun r hr => hπ r (by simp at hr ⊢; omega)) ⟨b, by simp; omega⟩
  have hfl : IsFloored m ξ π := ⟨hξ, hξ1, hfloor, hsum⟩
  obtain ⟨hk0, hkrow, -, hkdb, hkstat⟩ := lemma_2 m ξ π hfl
  set P : ℕ → ℕ → ℝ := fun a b => π a * kappa m ξ π a b with hP
  set φ : ℕ → ℕ → ℕ → ℝ := fun j a b => if j ≤ m then phi π j a b else 0 with hφdef
  have hγsymm : ∀ a b, gamma m ξ π b a = gamma m ξ π a b := by
    intro a b; unfold gamma; rw [min_comm, max_comm]
  have hγpos : ∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, 0 < gamma m ξ π a b := by
    intro a ha b hb
    simp only [Finset.mem_Icc] at ha hb
    unfold gamma
    have h1 := hπ (min a b) (by simp; omega)
    have h2 := hπ (max a b) (by simp; omega)
    have h3 := hCC (min a b) (max a b) (by omega) min_le_max (by omega)
    have : 0 < bigLambda m ξ := by linarith
    positivity
  have hrevA : ∀ a ∈ Icc 1 m, revAnchor m P a = π a := by
    intro a ha; unfold revAnchor; simp only [hP]; rw [← mul_sum, hkrow a ha, mul_one]
  have hrevI : ∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, a < b → revInterval P a b = 2 * gamma m ξ π a b := by
    intro a ha b hb hab
    obtain ⟨e1, e2⟩ := hkdb a ha b hb hab.ne
    unfold revInterval; simp only [hP]; rw [e1, e2]; ring
  have hrevI' : ∀ A ∈ Icc 1 m, ∀ B ∈ Icc 1 m, A ≠ B →
      revInterval P (min A B) (max A B) = 2 * gamma m ξ π A B := by
    intro A hA B hB hAB
    rcases lt_or_gt_of_ne hAB with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact hrevI A hA B hB h
    · rw [min_eq_right h.le, max_eq_left h.le, hγsymm]; exact hrevI B hB A hA h
  have hφnn : ∀ j a b, 0 ≤ φ j a b := by
    intro j a b
    simp only [hφdef]
    split_ifs with hj
    · unfold phi
      split_ifs with h1 h2
      · have := hπ b (by simp; omega)
        have := hCC 1 j (le_refl 1) (by omega) hj
        positivity
      · have := hπ b (by simp; omega)
        have := hπ a (by simp; omega)
        have := hCC a j h2.1 (by omega) hj
        have := hOC a j (by omega) hj
        positivity
      · exact le_refl 0
    · exact le_refl 0
  have hest : ∀ A ∈ Icc 1 m, ∀ B ∈ Icc 1 m, ∀ j ∈ Icc 1 m,
      est m ξ π g A B j = genEst m P φ g A B j := by
    intro A hA B hB j hj
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    unfold est genEst
    rw [hrevA A hA, if_pos (hπ A hA)]
    simp only [hφdef, if_pos hjm]
    by_cases hAB : A = B
    · simp [hAB]
    · rw [hrevI' A hA B hB hAB, if_pos hAB, if_pos ⟨hAB, by
        have := hγpos A hA B hB; linarith⟩]
  have hsupp0 : ∀ j ∈ Icc 1 m, ∀ a ∈ Icc 1 m, 0 < φ j 0 a → 0 < revAnchor m P a := by
    intro j _ a ha _; rw [hrevA a ha]; exact hπ a ha
  have hsuppI : ∀ j ∈ Icc 1 m, ∀ a ∈ Icc 1 m, ∀ b ∈ Ioc a m, 0 < φ j a b →
      0 < revInterval P a b := by
    intro j _ a ha b hb _
    have hb' : b ∈ Icc 1 m := by simp at ha hb ⊢; omega
    rw [hrevI a ha b hb' (Finset.mem_Ioc.mp hb).1]
    have := hγpos a ha b hb'; linarith
  have hflow : ∀ j ∈ Icc 1 m, g j = ∑ a ∈ Icc 1 m, φ j 0 a * g a +
      ∑ a ∈ Icc 1 m, ∑ b ∈ Ioc a m, φ j a b * (g b - g a) := by
    intro j hj
    simp only [hφdef, if_pos (Finset.mem_Icc.mp hj).2]
    exact oet1_flow m π g hπ j hj
  have hPnn : ∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, 0 ≤ P a b := fun a ha b hb =>
    mul_nonneg (hπ a ha).le (hk0 a ha b hb)
  have hP1 : ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, P a b = 1 := by
    simp only [hP]; rw [← hsum]; apply sum_congr rfl; intro a ha
    rw [← mul_sum, hkrow a ha, mul_one]
  refine ⟨⟨hPnn, hP1⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha; rw [← mul_sum, hkrow a ha, mul_one]
  · intro b hb; exact hkstat b hb
  · intro j hj
    have h1 := (lemma_1 m P hPnn hP1 φ hφnn g j hj (hsupp0 j hj) (hsuppI j hj) (hflow j hj)).1
    rw [← h1]
    apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb
    rw [hest a ha b hb j hj]
  · have hL3 := lemma_3 m P hPnn hP1 φ hφnn g hsupp0 hsuppI hflow π (fun j hj => (hπ j hj).le)
    have hLHS : ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m,
        π a * kappa m ξ π a b * ∑ j ∈ Icc 1 m, π j * est m ξ π g a b j ^ 2 =
        ∑ A ∈ Icc 1 m, ∑ B ∈ Icc 1 m, P A B * ∑ j ∈ Icc 1 m, π j * genEst m P φ g A B j ^ 2 := by
      apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb
      congr 1; apply sum_congr rfl; intro j hj; rw [hest a ha b hb j hj]
    rw [hLHS]
    refine le_trans hL3 ?_
    have hfA : (Icc 1 m).filter (fun a => 0 < revAnchor m P a) = Icc 1 m :=
      filter_true_of_mem (fun a ha => by rw [hrevA a ha]; exact hπ a ha)
    have hfI : ∀ a ∈ Icc 1 m, (Ioc a m).filter (fun b => 0 < revInterval P a b) = Ioc a m := by
      intro a ha
      refine filter_true_of_mem (fun b hb => ?_)
      have hb' : b ∈ Icc 1 m := by simp at ha hb ⊢; omega
      rw [hrevI a ha b hb' (Finset.mem_Ioc.mp hb).1]
      have := hγpos a ha b hb'; linarith
    have hI : ∑ a ∈ Icc 1 m, ∑ b ∈ (Ioc a m).filter (fun b => 0 < revInterval P a b),
          (g b - g a) ^ 2 / revInterval P a b * ∑ j ∈ Icc 1 m, π j * φ j a b ^ 2 =
        ∑ a ∈ Icc 1 m, ∑ b ∈ Ioc a m,
          (g b - g a) ^ 2 / revInterval P a b * ∑ j ∈ Icc 1 m, π j * φ j a b ^ 2 :=
      sum_congr rfl (fun a ha => by rw [hfI a ha])
    rw [hfA, hI]
    set Λ := bigLambda m ξ with hΛdef
    have hX : ∀ a ∈ Icc 1 m, g a ^ 2 / revAnchor m P a * ∑ j ∈ Icc 1 m, π j * φ j 0 a ^ 2 ≤
        C4 * Λ * (g a ^ 2 * (π a / massCC π 1 a)) := by
      intro a ha
      have ha' := Finset.mem_Icc.mp ha
      have hres : ∑ j ∈ Icc 1 m, π j * φ j 0 a ^ 2 = ∑ j ∈ Icc a m, π j * phi π j 0 a ^ 2 := by
        rw [← sum_subset (s₁ := Icc a m) (by intro x hx; simp at hx ⊢; omega)]
        · apply sum_congr rfl; intro j hj
          simp only [hφdef, if_pos (Finset.mem_Icc.mp hj).2]
        · intro j hj hj'
          simp at hj hj'
          have : phi π j 0 a = 0 := by unfold phi; split_ifs <;> first | rfl | omega
          simp [hφdef, this]
      rw [hrevA a ha, hres]
      have h := (h4 m ξ π hfl).1 a ha
      have hx : 0 ≤ g a ^ 2 * (π a / massCC π 1 a) := by
        have := hπ a ha; have := hCC 1 a le_rfl ha'.1 ha'.2; positivity
      calc g a ^ 2 / π a * ∑ j ∈ Icc a m, π j * phi π j 0 a ^ 2
          = g a ^ 2 * ((∑ j ∈ Icc a m, π j * phi π j 0 a ^ 2) / π a) := by ring
        _ ≤ g a ^ 2 * (C4 * (π a / massCC π 1 a)) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ ≤ C4 * Λ * (g a ^ 2 * (π a / massCC π 1 a)) := by
          nlinarith [mul_nonneg hC4.le hx]
    have hY : ∀ a ∈ Icc 1 m, ∀ b ∈ Ioc a m,
        (g b - g a) ^ 2 / revInterval P a b * ∑ j ∈ Icc 1 m, π j * φ j a b ^ 2 ≤
        C4 * Λ * ((g b - g a) ^ 2 * (π a * π b / (massOC π a b * massCC π a b))) := by
      intro a ha b hb
      have ha' := Finset.mem_Icc.mp ha
      have hb'' := Finset.mem_Ioc.mp hb
      have hb' : b ∈ Icc 1 m := by simp; omega
      have hres : ∑ j ∈ Icc 1 m, π j * φ j a b ^ 2 = ∑ j ∈ Icc b m, π j * phi π j a b ^ 2 := by
        rw [← sum_subset (s₁ := Icc b m) (by intro x hx; simp at hx ⊢; omega)]
        · apply sum_congr rfl; intro j hj
          simp only [hφdef, if_pos (Finset.mem_Icc.mp hj).2]
        · intro j hj hj'
          simp at hj hj'
          have : phi π j a b = 0 := by unfold phi; split_ifs <;> first | rfl | omega
          simp [hφdef, this]
      rw [hrevI a ha b hb' hb''.1, hres]
      have h := (h4 m ξ π hfl).2 a b ha'.1 hb''.1 hb''.2
      have hx : 0 ≤ (g b - g a) ^ 2 * (π a * π b / (massOC π a b * massCC π a b)) := by
        have := hπ a ha; have := hπ b hb'
        have := hCC a b ha'.1 hb''.1.le hb''.2; have := hOC a b hb''.1 hb''.2; positivity
      calc (g b - g a) ^ 2 / (2 * gamma m ξ π a b) * ∑ j ∈ Icc b m, π j * phi π j a b ^ 2
          = (g b - g a) ^ 2 * ((∑ j ∈ Icc b m, π j * phi π j a b ^ 2) / (2 * gamma m ξ π a b)) := by
            ring
        _ ≤ (g b - g a) ^ 2 * (C4 * Λ * (π a * π b / (massOC π a b * massCC π a b))) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = C4 * Λ * ((g b - g a) ^ 2 * (π a * π b / (massOC π a b * massCC π a b))) := by ring
    have hsum : ∑ a ∈ Icc 1 m, g a ^ 2 / revAnchor m P a * ∑ j ∈ Icc 1 m, π j * φ j 0 a ^ 2 +
        ∑ a ∈ Icc 1 m, ∑ b ∈ Ioc a m,
          (g b - g a) ^ 2 / revInterval P a b * ∑ j ∈ Icc 1 m, π j * φ j a b ^ 2 ≤
        C4 * Λ * (∑ a ∈ Icc 1 m, g a ^ 2 * (π a / massCC π 1 a) +
          ∑ a ∈ Icc 1 m, ∑ b ∈ Ioc a m,
            (g b - g a) ^ 2 * (π a * π b / (massOC π a b * massCC π a b))) := by
      rw [mul_add, mul_sum, mul_sum]
      exact add_le_add (sum_le_sum hX)
        (sum_le_sum fun a ha => by rw [mul_sum]; exact sum_le_sum (hY a ha))
    have h5' := h5 m ξ π g hfl
    have hV0 : 0 ≤ |g 1| + ∑ j ∈ Icc 2 m, |g j - g (j - 1)| :=
      add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
    have hg1 : |g 1| ≤ 1 := by
      have := hg 1 (by simp; omega); rw [abs_le]; constructor <;> linarith
    have hV2 : (|g 1| + ∑ j ∈ Icc 2 m, |g j - g (j - 1)|) ^ 2 ≤ 4 := by nlinarith
    have hΛ0 : 0 ≤ Λ := by linarith
    have hC4Λ : 0 ≤ C4 * Λ := by positivity
    have hC5Λ : 0 ≤ C5 * Λ := by positivity
    calc 2 * (_ + _) ≤ 2 * (C4 * Λ * (C5 * Λ * (|g 1| + ∑ j ∈ Icc 2 m, |g j - g (j - 1)|) ^ 2)) := by
          have := mul_le_mul_of_nonneg_left h5' hC4Λ
          linarith
      _ ≤ 2 * (C4 * Λ * (C5 * Λ * 4)) := by gcongr
      _ = 8 * C4 * C5 * Λ ^ 2 := by ring
  · intro a ha b hb j hj
    set g' : ℕ → ℝ := fun x => if x = 0 then 0 else g x with hg'
    have hg'0 : g' 0 = 0 := by simp [hg']
    have hg'r : ∀ j ∈ Icc 1 m, 0 ≤ g' j ∧ g' j ≤ 1 := by
      intro j hj
      have : j ≠ 0 := by simp at hj; omega
      simp only [hg', if_neg this]; exact hg j hj
    have e : est m ξ π g' a b j = est m ξ π g a b j := by
      have ha0 : a ≠ 0 := by simp at ha; omega
      have hb0 : b ≠ 0 := by simp at hb; omega
      have hmin : min a b ≠ 0 := by simp at ha hb; omega
      have hmax : max a b ≠ 0 := by simp at ha hb; omega
      unfold est; simp only [hg', if_neg ha0, if_neg hmin, if_neg hmax]
    rw [← e]; exact (lemma_9 m ξ π hfl g' hg'0).2 hg'r a ha b hb j hj
  · intro hmono a ha b hb j hj
    rw [hest a ha b hb j hj]
    exact (lemma_1 m P hPnn hP1 φ hφnn g j hj (hsupp0 j hj) (hsuppI j hj) (hflow j hj)).2
      (fun x hx => (hg x hx).1) hmono a ha b hb
