-- Prove2me | solution 2 for QMomentMatch.FirstBound.Supplement.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:27:59.942302+00:00
-- url     : https://prove2.me/submissions/ca1f3499-19b4-4c22-a9fa-021d9a402315

import Mathlib

theorem w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_L1 (S : Finset ℕ) : (∀ x ∈ S, 1 ≤ x) → S.card.factorial ≤ ∏ x ∈ S, x := by
  refine Finset.induction_on_max S ?_ ?_
  · intro _; simp
  · intro a s hlt ih hpos
    have ha : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Nat.factorial_succ]
    have hsub : s ⊆ Finset.Ico 1 a := by
      intro x hx
      have h1 := hlt x hx
      have h2 := hpos x (Finset.mem_insert_of_mem hx)
      simp only [Finset.mem_Ico]; omega
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    have ha1 := hpos a (Finset.mem_insert_self _ _)
    exact Nat.mul_le_mul (by omega) (ih fun x hx => hpos x (Finset.mem_insert_of_mem hx))

theorem w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_LP {α : Type} [DecidableEq α] (H : Finset α) (f : α → ℕ)
    (hinj : Set.InjOn f H) (hpos : ∀ h ∈ H, 1 ≤ f h) :
    H.card.factorial ≤ ∏ h ∈ H, f h := by
  have := w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_L1 (H.image f) (by
    intro x hx; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx; exact hpos h hh)
  rwa [Finset.prod_image (fun x hx y hy e => hinj hx hy e), Finset.card_image_of_injOn hinj] at this

theorem w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_LU {α : Type} [DecidableEq α] (H : Finset α) (f : α → ℕ) (n : ℕ)
    (hinj : Set.InjOn f H) (hpos : ∀ h ∈ H, 1 ≤ f h) (hle : ∀ h ∈ H, f h ≤ n) :
    H.card ≤ n ∧ ∏ h ∈ H, f h ≤ n.choose H.card * H.card.factorial := by
  have hsub : H.image f ⊆ Finset.Ico 1 (n + 1) := by
    intro x hx; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_Ico.2 ⟨hpos h hh, Nat.lt_succ_of_le (hle h hh)⟩
  have hcard : (H.image f).card = H.card := Finset.card_image_of_injOn hinj
  have hk : H.card ≤ n := by
    have := Finset.card_le_card hsub
    rw [hcard, Nat.card_Ico] at this; omega
  refine ⟨hk, ?_⟩
  have h1 := Finset.prod_sdiff (f := fun x : ℕ => x) hsub
  rw [Finset.prod_Ico_id_eq_factorial, Finset.prod_image (fun x hx y hy e => hinj hx hy e)] at h1
  have h2 := w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_L1 (Finset.Ico 1 (n + 1) \ H.image f) (by
    intro x hx; exact (Finset.mem_Ico.1 (Finset.mem_sdiff.1 hx).1).1)
  rw [Finset.card_sdiff_of_subset hsub, hcard, Nat.card_Ico, Nat.add_sub_cancel] at h2
  have h3 := Nat.choose_mul_factorial_mul_factorial hk
  apply Nat.le_of_mul_le_mul_right (c := (n - H.card).factorial) _ (Nat.factorial_pos _)
  calc (∏ h ∈ H, f h) * (n - H.card).factorial
      ≤ (∏ h ∈ H, f h) * ∏ x ∈ Finset.Ico 1 (n + 1) \ H.image f, x := Nat.mul_le_mul_left _ h2
    _ = n.factorial := by rw [mul_comm]; exact h1
    _ = n.choose H.card * H.card.factorial * (n - H.card).factorial := h3.symm

theorem w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_choose_mul_le (m n a b : ℕ) :
    m.choose a * n.choose b ≤ (m + n).choose (a + b) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => m.choose ij.1 * n.choose ij.2)
    (fun _ _ => Nat.zero_le _) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl : (a, b) ∈ Finset.HasAntidiagonal.antidiagonal (a + b))

theorem w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_choose_succ_le (n k : ℕ) : (n + 1).choose (k + 1) ≤ 2 ^ n := by
  rw [Nat.choose_succ_succ]
  by_cases hk : k + 1 ≤ n
  · rw [← Nat.sum_range_choose n]
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]; omega
    have := Finset.sum_le_sum_of_subset (f := fun m => n.choose m) hsub
    rwa [Finset.sum_pair (by omega)] at this
  · rw [Nat.choose_eq_zero_of_lt (show n < k + 1 by omega), add_zero]; exact Nat.choose_le_two_pow _ _

theorem w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_dist_abs (a b : ℕ) : |(a : ℝ) - (b : ℝ)| = ((Nat.dist a b : ℕ) : ℝ) := by
  unfold Nat.dist
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    rw [sub_nonneg]; exact_mod_cast h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg]
    rw [sub_nonneg]; exact_mod_cast h

theorem w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_main (A d : ℕ) (hA : 2 ≤ A) (hd : d ≤ A) (s : Fin (d + 1) → ℕ)
    (hs : StrictMono s) (hsA : ∀ i, s i ≤ A) :
    ∀ t : ℕ, t ≤ A →
      ∑ i, |∏ h ∈ Finset.univ.erase i, ((t : ℝ) - (s h : ℝ)) / ((s i : ℝ) - (s h : ℝ))| ≤
        (4 : ℝ) ^ (A - 1) := by
  intro t ht
  have hinj := hs.injective
  have hne : ∀ i h : Fin (d+1), h ≠ i → (s i : ℝ) - (s h : ℝ) ≠ 0 := by
    intro i h hh; rw [sub_ne_zero]; exact_mod_cast fun e => hh (hinj e).symm
  by_cases hnode : ∃ k, s k = t
  · obtain ⟨k, rfl⟩ := hnode
    have h1 : ∀ i, |∏ h ∈ Finset.univ.erase i, ((s k : ℝ) - (s h : ℝ)) / ((s i : ℝ) - (s h : ℝ))|
        = if i = k then 1 else 0 := by
      intro i
      split_ifs with hik
      · subst hik
        rw [Finset.prod_eq_one]
        · simp
        · intro h hh; exact div_self (hne i h (Finset.ne_of_mem_erase hh))
      · rw [Finset.prod_eq_zero (i := k) (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ _⟩)
          (by simp)]
        simp
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact one_le_pow₀ (by norm_num)
  · push Not at hnode
    have hdA : d + 1 ≤ A := by
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (d+1))))
        (t := (Finset.range (A+1)).erase t) s
        (by intro i _; simp [hnode i, Nat.lt_succ_of_le (hsA i)]) (hinj.injOn)
      rw [Finset.card_erase_of_mem (by simp; omega)] at this
      simpa using this
    have hterm : ∀ i : Fin (d+1),
        |∏ h ∈ Finset.univ.erase i, ((t : ℝ) - (s h : ℝ)) / ((s i : ℝ) - (s h : ℝ))|
          ≤ (A.choose d : ℝ) * (d.choose i : ℝ) := by
      intro i
      set H := (Finset.univ : Finset (Fin (d+1))).erase i with hH
      have hcardH : H.card = d := by simp [hH]
      rw [Finset.abs_prod, Finset.prod_congr rfl (fun h _ => abs_div _ _), Finset.prod_div_distrib]
      have hN : ∏ h ∈ H, |(t:ℝ) - (s h : ℝ)| = ((∏ h ∈ H, Nat.dist t (s h) : ℕ) : ℝ) := by
        push_cast; exact Finset.prod_congr rfl fun h _ => w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_dist_abs _ _
      have hD : ∏ h ∈ H, |(s i:ℝ) - (s h : ℝ)| = ((∏ h ∈ H, Nat.dist (s i) (s h) : ℕ) : ℝ) := by
        push_cast; exact Finset.prod_congr rfl fun h _ => w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_dist_abs _ _
      rw [hN, hD]
      have hDlow : i.val.factorial * (d - i.val).factorial ≤ ∏ h ∈ H, Nat.dist (s i) (s h) := by
        have hsplit : H = Finset.Iio i ∪ Finset.Ioi i := by
          ext h; simp [hH, lt_or_lt_iff_ne]
        have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
          rw [Finset.disjoint_left]; intro h h1 h2
          simp only [Finset.mem_Iio, Finset.mem_Ioi] at h1 h2; exact lt_asymm h1 h2
        rw [hsplit, Finset.prod_union hdisj]
        apply Nat.mul_le_mul
        · have := w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_LP (Finset.Iio i) (fun h => Nat.dist (s i) (s h))
            (by
              intro x hx y hy e
              have hx' := hs (Finset.mem_Iio.1 hx)
              have hy' := hs (Finset.mem_Iio.1 hy)
              simp only [Nat.dist] at e
              exact hinj (by omega))
            (by
              intro x hx
              have hx' := hs (Finset.mem_Iio.1 hx)
              simp only [Nat.dist]; omega)
          rwa [Fin.card_Iio] at this
        · have := w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_LP (Finset.Ioi i) (fun h => Nat.dist (s i) (s h))
            (by
              intro x hx y hy e
              have hx' := hs (Finset.mem_Ioi.1 hx)
              have hy' := hs (Finset.mem_Ioi.1 hy)
              simp only [Nat.dist] at e
              exact hinj (by omega))
            (by
              intro x hx
              have hx' := hs (Finset.mem_Ioi.1 hx)
              simp only [Nat.dist]; omega)
          rw [Fin.card_Ioi] at this
          have e : d + 1 - 1 - (i : ℕ) = d - i := by omega
          rwa [e] at this
      have hNup : ∏ h ∈ H, Nat.dist t (s h) ≤ A.choose d * d.factorial := by
        rw [← Finset.prod_filter_mul_prod_filter_not H (fun h => s h < t)]
        obtain ⟨ha, hPa⟩ := w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_LU (H.filter (fun h => s h < t)) (fun h => Nat.dist t (s h)) t
          (by
            intro x hx y hy e
            have hx' := (Finset.mem_filter.1 hx).2
            have hy' := (Finset.mem_filter.1 hy).2
            simp only [Nat.dist] at e
            exact hinj (by omega))
          (by intro x hx; have hx' := (Finset.mem_filter.1 hx).2; simp only [Nat.dist]; omega)
          (by intro x hx; have hx' := (Finset.mem_filter.1 hx).2; simp only [Nat.dist]; omega)
        obtain ⟨hb, hPb⟩ := w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_LU (H.filter (fun h => ¬ s h < t))
          (fun h => Nat.dist t (s h)) (A - t)
          (by
            intro x hx y hy e
            have hx' := (Finset.mem_filter.1 hx).2
            have hy' := (Finset.mem_filter.1 hy).2
            have := hnode x; have := hnode y
            simp only [Nat.dist] at e
            exact hinj (by omega))
          (by
            intro x hx; have hx' := (Finset.mem_filter.1 hx).2; have := hnode x
            simp only [Nat.dist]; omega)
          (by
            intro x hx; have hx' := (Finset.mem_filter.1 hx).2; have := hsA x
            simp only [Nat.dist]; omega)
        have hab : (H.filter (fun h => s h < t)).card + (H.filter (fun h => ¬ s h < t)).card = d := by
          rw [Finset.card_filter_add_card_filter_not, hcardH]
        calc _ ≤ (t.choose (H.filter (fun h => s h < t)).card * (H.filter (fun h => s h < t)).card.factorial)
              * ((A - t).choose (H.filter (fun h => ¬ s h < t)).card
                * (H.filter (fun h => ¬ s h < t)).card.factorial) := Nat.mul_le_mul hPa hPb
          _ = (t.choose (H.filter (fun h => s h < t)).card
                * (A - t).choose (H.filter (fun h => ¬ s h < t)).card)
              * ((H.filter (fun h => s h < t)).card.factorial
                * (H.filter (fun h => ¬ s h < t)).card.factorial) := by ring
          _ ≤ (t + (A - t)).choose ((H.filter (fun h => s h < t)).card
                + (H.filter (fun h => ¬ s h < t)).card)
              * ((H.filter (fun h => s h < t)).card
                + (H.filter (fun h => ¬ s h < t)).card).factorial :=
              Nat.mul_le_mul (w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_choose_mul_le _ _ _ _)
                (Nat.le_of_dvd (Nat.factorial_pos _)
                  (Nat.factorial_mul_factorial_dvd_factorial_add _ _))
          _ = A.choose d * d.factorial := by rw [hab, Nat.add_sub_cancel' ht]
      have hDpos : (0:ℝ) < ((∏ h ∈ H, Nat.dist (s i) (s h) : ℕ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le
          (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hDlow
      rw [div_le_iff₀ hDpos]
      have hi : i.val ≤ d := Nat.lt_succ_iff.1 i.2
      have hfac := Nat.choose_mul_factorial_mul_factorial hi
      have : ∏ h ∈ H, Nat.dist t (s h)
          ≤ A.choose d * d.choose i * ∏ h ∈ H, Nat.dist (s i) (s h) := by
        calc _ ≤ A.choose d * d.factorial := hNup
          _ = A.choose d * d.choose i * (i.val.factorial * (d - i.val).factorial) := by
              rw [← hfac]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ hDlow
      exact_mod_cast this
    calc ∑ i, |∏ h ∈ Finset.univ.erase i, ((t : ℝ) - (s h : ℝ)) / ((s i : ℝ) - (s h : ℝ))|
        ≤ ∑ i : Fin (d+1), (A.choose d : ℝ) * (d.choose i : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (A.choose d : ℝ) * 2 ^ d := by
          rw [← Finset.mul_sum]; congr 1
          have := Nat.sum_range_choose d
          rw [← Fin.sum_univ_eq_sum_range (fun m => d.choose m) (d+1)] at this
          exact_mod_cast this
      _ ≤ 2 ^ (A-1) * 2 ^ (A-1) := by
          have h1 : A.choose d ≤ 2 ^ (A-1) := by
            rw [← Nat.choose_symm hd]
            have e1 : A = (A - 1) + 1 := by omega
            have e2 : A - d = (A - d - 1) + 1 := by omega
            rw [e2]; conv_lhs => rw [e1]
            exact w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_choose_succ_le _ _
          have h2 : (2:ℝ)^d ≤ 2^(A-1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h1' : (A.choose d : ℝ) ≤ 2^(A-1) := by exact_mod_cast h1
          exact mul_le_mul h1' h2 (by positivity) (by positivity)
      _ = 4 ^ (A-1) := by rw [← mul_pow]; norm_num

open Polynomial in
theorem solution (A d : ℕ) (hA : 2 ≤ A) (hd : d ≤ A) (s : Fin (d + 1) → ℕ)
    (hs : StrictMono s) (hsA : ∀ i, s i ≤ A) :
    (∀ P : ℝ[X], P.natDegree ≤ d → ∀ x : ℝ,
      P.eval x = ∑ i, P.eval (s i : ℝ) *
        ∏ h ∈ Finset.univ.erase i, (x - (s h : ℝ)) / ((s i : ℝ) - (s h : ℝ))) ∧
    (∀ t : ℕ, t ≤ A →
      ∑ i, |∏ h ∈ Finset.univ.erase i, ((t : ℝ) - (s h : ℝ)) / ((s i : ℝ) - (s h : ℝ))| ≤
        (4 : ℝ) ^ (A - 1)) := by
  refine ⟨?_, w14_QMomentMatch_FirstBound_Supplement_lemma_3_5_main A d hA hd s hs hsA⟩
  intro P hP x
  have hinj : Set.InjOn (fun i : Fin (d+1) => (s i : ℝ)) (Finset.univ : Finset (Fin (d+1))) := by
    intro a _ b _ e
    have e2 : (s a : ℝ) = (s b : ℝ) := e
    exact hs.injective (by exact_mod_cast e2)
  have hdeg : P.degree < (Finset.univ : Finset (Fin (d+1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
  have h := Lagrange.eq_interpolate hinj hdeg
  conv_lhs => rw [h]
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor,
    Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [div_eq_inv_mul]
