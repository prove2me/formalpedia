-- Prove2me | solution 1 for ProjReflGrad.Adaptive.bounded_and_steps_vanish
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:21:06.299691+00:00
-- url     : https://prove2.me/submissions/a5a56fea-5ec7-4598-aa0d-60e436992061

import Mathlib
import Definitions.hex_b2.hex_ca.Def_ProjReflGrad_Adaptive_Setting

open ProjReflGrad.Weak ProjReflGrad.Adaptive

lemma prg43_proj_vi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) (w : H) :
    proj C w ∈ C ∧ ∀ q ∈ C, inner ℝ (w - proj C w) (q - proj C w) ≤ 0 := by
  obtain ⟨v, hvC, hv⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv w
  have hbdd : BddBelow (Set.range fun q : C => ‖w - q‖) := ⟨0, by rintro _ ⟨q, rfl⟩; positivity⟩
  have hex : ∃ p, IsProj C w p := ⟨v, hvC, fun q hq => hv ▸ ciInf_le hbdd ⟨q, hq⟩⟩
  have hp : IsProj C w (proj C w) := by
    unfold proj; rw [dif_pos hex]; exact hex.choose_spec
  refine ⟨hp.1, (norm_eq_iInf_iff_real_inner_le_zero hcv hp.1).1 ?_⟩
  apply le_antisymm
  · haveI : Nonempty C := ⟨⟨_, hp.1⟩⟩
    exact le_ciInf fun q => hp.2 q q.2
  · exact ciInf_le hbdd ⟨_, hp.1⟩

lemma prg43_corr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b p d g Fc : H) (l μ τ α : ℝ) (hτ : 0 ≤ τ) (hα : 0 ≤ α)
    (h1 : inner ℝ (p - μ • g - a) (b - a) ≤ 0) (h2 : inner ℝ (p - μ • g - a) (p - a) ≤ 0)
    (hw : ‖l • Fc - (τ * μ) • g‖ ≤ α * ‖(a + τ • (a - p)) - d‖) :
    -‖b - a‖ ^ 2 + 2 * l * inner ℝ Fc ((a + τ • (a - p)) - b)
      + (1 - α * (1 + Real.sqrt 2)) * ‖a - (a + τ • (a - p))‖ ^ 2
      - α * ‖a - d‖ ^ 2 + (1 - Real.sqrt 2 * α) * ‖b - (a + τ • (a - p))‖ ^ 2 ≤ 0 := by
  set e := a - p with he
  set f := b - a with hf
  set c := a + τ • e with hc
  set w := l • Fc - (τ * μ) • g with hwdef
  have hbc : b - c = f - τ • e := by rw [hc, hf]; abel
  have hac : a - c = -(τ • e) := by rw [hc]; abel
  have hcb : c - b = τ • e - f := by rw [← neg_sub, hbc]; abel
  have hpa : p - μ • g - a = -e - μ • g := by rw [he]; abel
  have hpa2 : p - a = -e := by rw [he]; abel
  rw [hpa] at h1
  rw [hpa, hpa2] at h2
  have E1 : ‖b - c‖ ^ 2 = ‖f‖ ^ 2 - 2 * τ * inner ℝ e f + τ ^ 2 * ‖e‖ ^ 2 := by
    rw [hbc, norm_sub_sq_real, inner_smul_right, norm_smul, real_inner_comm, Real.norm_eq_abs,
      abs_of_nonneg hτ]; ring
  have E2 : ‖a - c‖ ^ 2 = τ ^ 2 * ‖e‖ ^ 2 := by
    rw [hac, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]; ring
  have E3 : -inner ℝ e f - μ * inner ℝ g f ≤ 0 := by
    simpa [inner_sub_left, inner_neg_left, inner_smul_left] using h1
  have E4 : ‖e‖ ^ 2 + μ * inner ℝ g e ≤ 0 := by
    have := h2
    simp only [inner_neg_right, inner_sub_left, inner_neg_left, inner_smul_left,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real] at this
    linarith
  have E5 : l * inner ℝ Fc (c - b) = inner ℝ w (c - b) + τ * μ * (τ * inner ℝ g e - inner ℝ g f) := by
    have : l • Fc = w + (τ * μ) • g := by rw [hwdef]; abel
    rw [← real_inner_smul_left, this, inner_add_left, real_inner_smul_left, hcb]
    simp only [inner_sub_right, inner_smul_right]
  have E6 : inner ℝ w (c - b) ≤ α * (‖a - c‖ + ‖a - d‖) * ‖b - c‖ := by
    calc inner ℝ w (c - b) ≤ ‖w‖ * ‖c - b‖ := real_inner_le_norm _ _
      _ ≤ (α * ‖c - d‖) * ‖b - c‖ := by
          rw [norm_sub_rev c b]; exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ α * (‖a - c‖ + ‖a - d‖) * ‖b - c‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hα
          calc ‖c - d‖ = ‖(a - d) - (a - c)‖ := by congr 1; abel
            _ ≤ ‖a - d‖ + ‖a - c‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
  have T1 : τ * (τ * (‖e‖ ^ 2 + μ * inner ℝ g e)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hτ (mul_nonpos_of_nonneg_of_nonpos hτ E4)
  have T2 : τ * (-inner ℝ e f - μ * inner ℝ g f) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ E3
  set U := ‖a - c‖
  set V := ‖a - d‖
  set W := ‖b - c‖
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have Q : 2 * (U + V) * W ≤ (1 + Real.sqrt 2) * U ^ 2 + V ^ 2 + Real.sqrt 2 * W ^ 2 := by
    nlinarith [sq_nonneg ((1 + Real.sqrt 2) * U - W), sq_nonneg (V - W)]
  have Qα := mul_le_mul_of_nonneg_left Q hα
  have : 2 * l * inner ℝ Fc (c - b) = 2 * (l * inner ℝ Fc (c - b)) := by ring
  rw [this, E5]
  nlinarith [E1, E2]

lemma prg43_corr' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → H) (a b p c d : H) (l μ τ α : ℝ) (hτ : 0 ≤ τ) (hα : 0 ≤ α)
    (hc : c = a + τ • (a - p))
    (h1 : inner ℝ (p - μ • F d - a) (b - a) ≤ 0) (h2 : inner ℝ (p - μ • F d - a) (p - a) ≤ 0)
    (hw : ‖l • F c - (τ * μ) • F d‖ ≤ α * ‖c - d‖) :
    tTest F α a b c d l ≤ 0 := by
  subst hc
  unfold tTest
  have := prg43_corr a b p d (F d) (F (a + τ • (a - p))) l μ τ α hτ hα h1 h2 hw
  exact this

lemma prg43_basic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c z Fc Fz : H) (l : ℝ) (hl : 0 ≤ l)
    (hvi : inner ℝ (a - l • Fc - b) (z - b) ≤ 0) (hmono : 0 ≤ inner ℝ (Fc - Fz) (c - z)) :
    ‖b - z‖ ^ 2 ≤ ‖a - z‖ ^ 2 - ‖b - a‖ ^ 2 + 2 * l * inner ℝ Fc (c - b)
      - 2 * l * inner ℝ Fz (c - z) := by
  have e1 : a - z = (a - b) + (b - z) := by abel
  have e2 : ‖a - z‖ ^ 2 = ‖a - b‖ ^ 2 + 2 * inner ℝ (a - b) (b - z) + ‖b - z‖ ^ 2 := by
    rw [e1, norm_add_sq_real]
  have e3 : inner ℝ (a - l • Fc - b) (z - b) = - inner ℝ (a - b) (b - z) + l * inner ℝ Fc (b - z) := by
    have : a - l • Fc - b = (a - b) - l • Fc := by abel
    rw [this, inner_sub_left, real_inner_smul_left, ← neg_sub b z, inner_neg_right, inner_neg_right]
    ring
  have e4 : inner ℝ Fc (b - z) = inner ℝ Fc (c - z) - inner ℝ Fc (c - b) := by
    rw [← inner_sub_right]; congr 1; abel
  have e5 : inner ℝ (Fc - Fz) (c - z) = inner ℝ Fc (c - z) - inner ℝ Fz (c - z) := inner_sub_left _ _ _
  have m := mul_le_mul_of_nonneg_left hmono hl
  rw [norm_sub_rev b a]
  nlinarith

lemma prg43_stepCap_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → H) (α lamBar : ℝ) (yp : H) (taup lamp : ℝ) (y : H) (tau : ℝ)
    (hα : 0 ≤ α) (hb : 0 ≤ lamBar) (htp : 0 ≤ taup) (hlp : 0 ≤ lamp) (ht : 0 ≤ tau) :
    0 ≤ stepCap F α lamBar yp taup lamp y tau := by
  unfold stepCap
  have h1 : 0 ≤ (1 + taup) / tau * lamp := by positivity
  split_ifs
  · exact le_min h1 hb
  · exact le_min (by positivity) (le_min h1 hb)

theorem prg410_lemma_4_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hCcl : IsClosed C) (hCcv : Convex ℝ C) (F : H → H) (hC2 : ProjReflGrad.Weak.IsMonotoneMap F)
    (α lamInit lamBar : ℝ) (hα0 : 0 < α) (hα1 : α < Real.sqrt 2 - 1)
    (hlamBar : 0 < lamBar) (x y : ℕ → H) (lam tau : ℕ → ℝ)
    (hrun : ProjReflGrad.Adaptive.IsAdaptiveRun C F α lamInit lamBar x y lam tau) (z : H)
    (hz : z ∈ ProjReflGrad.Weak.solSet C F) :
    ∀ n, 1 ≤ n →
      ‖x (n + 1) - z‖ ^ 2 ≤ ‖x n - z‖ ^ 2 - (1 - α * (1 + Real.sqrt 2)) * ‖x n - y n‖ ^ 2
        - (1 - Real.sqrt 2 * α) * ‖x (n + 1) - y n‖ ^ 2 + α * ‖x n - y (n - 1)‖ ^ 2
        - 2 * lam n * inner ℝ (F z) (y n - z) := by
  obtain ⟨hx0, -, hl0, ht0, hx1, hstep⟩ := hrun
  have hne : C.Nonempty := ⟨z, hz.1⟩
  have PV := prg43_proj_vi C hne hCcl hCcv
  -- invariant: 0 ≤ λ_n, 0 ≤ τ_n
  have inv : ∀ n, 0 ≤ lam n ∧ 0 ≤ tau n := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, by rw [ht0]; norm_num⟩
      rw [hl0]; unfold initStep
      split_ifs
      · exact hlamBar.le
      · exact le_min (by positivity) hlamBar.le
    | succ m ih =>
      have h := hstep (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h
      rcases h with ⟨-, -, hl, ht, -⟩ | ⟨-, hle, -, ht, hl, -⟩ | ⟨-, -, ht, -, -, hl, -⟩
      · rw [hl, ht]
        exact ⟨prg43_stepCap_nonneg _ _ _ _ _ _ _ _ hα0.le hlamBar.le ih.2 ih.1 zero_le_one,
          zero_le_one⟩
      · rw [ht]; exact ⟨ih.1.trans hl.1, zero_le_one⟩
      · exact ⟨(mul_nonneg ht.1.le ih.1).trans hl.1, ht.1.le⟩
  -- every new iterate is a projection step
  have xproj : ∀ m, x (m + 1) = proj C (x m - lam m • F (y m)) := by
    intro m
    cases m with
    | zero => exact hx1
    | succ k =>
      have h := hstep (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h
      rcases h with ⟨-, hy, hl, -, hx⟩ | ⟨-, -, -, -, -, -, hx⟩ | ⟨-, -, -, -, -, -, -, hx⟩
      · rw [hx, hy, hl]
      · exact hx
      · exact hx
  have xC : ∀ m, x m ∈ C := by
    intro m
    cases m with
    | zero => exact hx0
    | succ k => rw [xproj k]; exact (PV _).1
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- the test quantity of the final data is ≤ 0
  have hT : tTest F α (x (m + 1)) (x (m + 2)) (y (m + 1)) (y m) (lam (m + 1)) ≤ 0 := by
    have hvi := (PV (x m - lam m • F (y m))).2
    rw [← xproj m] at hvi
    have h1 := hvi _ (xC (m + 2))
    have h2 := hvi _ (xC m)
    have h := hstep (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    rcases h with ⟨hth, hy, hl, -, hx⟩ | ⟨-, -, hy, -, -, hw, -⟩ | ⟨-, -, ht, hy, -, -, hw, -⟩
    · rw [hy, hl, hx]; exact hth
    · refine prg43_corr' F _ _ (x m) _ _ _ (lam m) 1 α zero_le_one hα0.le ?_ h1 h2 ?_
      · rw [hy]; module
      · rw [one_mul]; exact hw
    · exact prg43_corr' F _ _ (x m) _ _ _ (lam m) (tau (m + 1)) α ht.1.le hα0.le hy h1 h2 hw
  have hB := prg43_basic (x (m + 1)) (x (m + 2)) (y (m + 1)) z (F (y (m + 1))) (F z) (lam (m + 1))
    (inv (m + 1)).1 (by
      have hv := (PV (x (m + 1) - lam (m + 1) • F (y (m + 1)))).2 z hz.1
      rw [← xproj (m + 1)] at hv; exact hv) (hC2 _ _)
  unfold tTest at hT
  rw [norm_sub_rev (x (m + 2)) (y (m + 1))] at hT ⊢
  linarith

lemma prg410_stepCap_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → H) (α lamBar : ℝ) (yp : H) (taup lamp : ℝ) (y : H) (tau : ℝ) :
    stepCap F α lamBar yp taup lamp y tau ≤ (1 + taup) / tau * lamp := by
  unfold stepCap
  split_ifs
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)

theorem prgb_eq_4_10 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hCcl : IsClosed C) (hCcv : Convex ℝ C) (F : H → H) (hC2 : ProjReflGrad.Weak.IsMonotoneMap F)
    (α lamInit lamBar : ℝ) (hα0 : 0 < α) (hα1 : α < Real.sqrt 2 - 1)
    (hlamBar : 0 < lamBar) (x y : ℕ → H) (lam tau : ℕ → ℝ)
    (hrun : ProjReflGrad.Adaptive.IsAdaptiveRun C F α lamInit lamBar x y lam tau) (z : H) (hz : z ∈ ProjReflGrad.Weak.solSet C F) :
    (∀ n, 1 ≤ n → tau n * lam n ≤ (1 + tau (n - 1)) * lam (n - 1)) ∧
    ∀ n, 1 ≤ n →
      ‖x (n + 1) - z‖ ^ 2 + α * ‖x (n + 1) - y n‖ ^ 2
          + 2 * lam n * (1 + tau n) * inner ℝ (F z) (x n - z)
        ≤ ‖x n - z‖ ^ 2 + α * ‖x n - y (n - 1)‖ ^ 2
          + 2 * lam (n - 1) * (1 + tau (n - 1)) * inner ℝ (F z) (x (n - 1) - z)
          - (1 - α * (1 + Real.sqrt 2)) * (‖x n - y n‖ ^ 2 + ‖x (n + 1) - y n‖ ^ 2) := by
  have L43 := prg410_lemma_4_3 C hCcl hCcv F hC2 α lamInit lamBar hα0 hα1 hlamBar x y lam tau hrun z hz
  obtain ⟨hx0, -, -, -, hx1, hstep⟩ := hrun
  have hne : C.Nonempty := ⟨z, hz.1⟩
  have PV := prg43_proj_vi C hne hCcl hCcv
  have xC : ∀ m, x m ∈ C := by
    intro m
    cases m with
    | zero => exact hx0
    | succ k =>
      cases k with
      | zero => rw [hx1]; exact (PV _).1
      | succ j =>
        have h := hstep (j + 1) (by omega)
        simp only [Nat.add_sub_cancel] at h
        rcases h with ⟨-, -, -, -, hx⟩ | ⟨-, -, -, -, -, -, hx⟩ | ⟨-, -, -, -, -, -, -, hx⟩ <;>
          rw [hx] <;> exact (PV _).1
  -- step facts: τ_n λ_n ≤ (1+τ_{n-1})λ_{n-1} and y_n = x_n + τ_n (x_n - x_{n-1})
  have key : ∀ n, 1 ≤ n → tau n * lam n ≤ (1 + tau (n - 1)) * lam (n - 1) ∧
      y n = x n + tau n • (x n - x (n - 1)) := by
    intro n hn
    have h := hstep n hn
    rcases h with ⟨-, hy, hl, ht, -⟩ | ⟨-, -, hy, ht, hl, -⟩ | ⟨-, -, ht, hy, -, hl, -⟩
    · refine ⟨?_, ?_⟩
      · rw [ht, hl, one_mul]
        have := prg410_stepCap_le F α lamBar (y (n - 1)) (tau (n - 1)) (lam (n - 1))
          ((2 : ℝ) • x n - x (n - 1)) 1
        rwa [div_one] at this
      · rw [hy, ht]; module
    · refine ⟨?_, ?_⟩
      · rw [ht, one_mul]
        have := prg410_stepCap_le F α lamBar (y (n - 1)) (tau (n - 1)) (lam (n - 1))
          ((2 : ℝ) • x n - x (n - 1)) 1
        rw [div_one] at this
        exact hl.2.trans this
      · rw [hy, ht]; module
    · refine ⟨?_, hy⟩
      have h1 := hl.2.trans (prg410_stepCap_le F α lamBar (y (n - 1)) (tau (n - 1)) (lam (n - 1))
          (y n) (tau n))
      have h2 := mul_le_mul_of_nonneg_left h1 ht.1.le
      calc tau n * lam n ≤ tau n * ((1 + tau (n - 1)) / tau n * lam (n - 1)) := h2
        _ = (1 + tau (n - 1)) * lam (n - 1) := by field_simp [ht.1.ne']
  refine ⟨fun n hn => (key n hn).1, ?_⟩
  intro n hn
  obtain ⟨hk, hy⟩ := key n hn
  have hL := L43 n hn
  have hFz : 0 ≤ inner ℝ (F z) (x (n - 1) - z) := hz.2 _ (xC _)
  have hyz : inner ℝ (F z) (y n - z) =
      (1 + tau n) * inner ℝ (F z) (x n - z) - tau n * inner ℝ (F z) (x (n - 1) - z) := by
    have : y n - z = (1 + tau n) • (x n - z) - tau n • (x (n - 1) - z) := by rw [hy]; module
    rw [this, inner_sub_right, inner_smul_right, inner_smul_right]
  have hm := mul_le_mul_of_nonneg_right hk hFz
  rw [hyz] at hL
  nlinarith

lemma prgb_inv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (C : Set H) (F : H → H)
    (α lamInit lamBar : ℝ) (hα0 : 0 < α) (hlamBar : 0 < lamBar) (x y : ℕ → H) (lam tau : ℕ → ℝ)
    (hrun : ProjReflGrad.Adaptive.IsAdaptiveRun C F α lamInit lamBar x y lam tau) :
    ∀ n, 0 ≤ lam n ∧ 0 ≤ tau n := by
  obtain ⟨-, -, hl0, ht0, -, hstep⟩ := hrun
  intro n
  induction n with
  | zero =>
    refine ⟨?_, by rw [ht0]; norm_num⟩
    rw [hl0]; unfold initStep
    split_ifs
    · exact hlamBar.le
    · exact le_min (by positivity) hlamBar.le
  | succ m ih =>
    have h := hstep (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    rcases h with ⟨-, -, hl, ht, -⟩ | ⟨-, hle, -, ht, hl, -⟩ | ⟨-, -, ht, -, -, hl, -⟩
    · rw [hl, ht]
      exact ⟨prg43_stepCap_nonneg _ _ _ _ _ _ _ _ hα0.le hlamBar.le ih.2 ih.1 zero_le_one,
        zero_le_one⟩
    · rw [ht]; exact ⟨ih.1.trans hl.1, zero_le_one⟩
    · exact ⟨(mul_nonneg ht.1.le ih.1).trans hl.1, ht.1.le⟩

lemma prgb_xC {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C) (F : H → H)
    (α lamInit lamBar : ℝ) (x y : ℕ → H) (lam tau : ℕ → ℝ)
    (hrun : ProjReflGrad.Adaptive.IsAdaptiveRun C F α lamInit lamBar x y lam tau) :
    ∀ m, x m ∈ C := by
  obtain ⟨hx0, -, -, -, hx1, hstep⟩ := hrun
  have PV := prg43_proj_vi C hne hCcl hCcv
  intro m
  cases m with
  | zero => exact hx0
  | succ k =>
    cases k with
    | zero => rw [hx1]; exact (PV _).1
    | succ j =>
      have h := hstep (j + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h
      rcases h with ⟨-, -, -, -, hx⟩ | ⟨-, -, -, -, -, -, hx⟩ | ⟨-, -, -, -, -, -, -, hx⟩ <;>
        rw [hx] <;> exact (PV _).1

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hCcl : IsClosed C) (hCcv : Convex ℝ C) (F : H → H) (L : ℝ)
    (hC1 : (ProjReflGrad.Weak.solSet C F).Nonempty) (hC2 : ProjReflGrad.Weak.IsMonotoneMap F) (hL : 0 < L) (hC3 : ProjReflGrad.Weak.IsLipschitzMap F L)
    (α lamInit lamBar : ℝ) (hα0 : 0 < α) (hα1 : α < Real.sqrt 2 - 1) (hlamInit : 0 < lamInit)
    (hlamBar : 0 < lamBar) (x y : ℕ → H) (lam tau : ℕ → ℝ)
    (hrun : ProjReflGrad.Adaptive.IsAdaptiveRun C F α lamInit lamBar x y lam tau) :
    Bornology.IsBounded (Set.range x) ∧
      Filter.Tendsto (fun n => ‖x (n + 1) - y n‖) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => ‖x (n + 1) - x n‖) Filter.atTop (nhds 0) := by
  obtain ⟨z, hz⟩ := hC1
  have E := (prgb_eq_4_10 C hCcl hCcv F hC2 α lamInit lamBar hα0 hα1 hlamBar x y lam tau hrun z hz).2
  have inv := prgb_inv C F α lamInit lamBar hα0 hlamBar x y lam tau hrun
  have xC := prgb_xC C ⟨z, hz.1⟩ hCcl hCcv F α lamInit lamBar x y lam tau hrun
  set c := 1 - α * (1 + Real.sqrt 2) with hc
  have hcpos : 0 < c := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  set a : ℕ → ℝ := fun k => ‖x (k + 1) - z‖ ^ 2 + α * ‖x (k + 1) - y k‖ ^ 2
    + 2 * lam k * (1 + tau k) * inner ℝ (F z) (x k - z) with ha
  set d : ℕ → ℝ := fun k => ‖x (k + 1) - y (k + 1)‖ ^ 2 + ‖x (k + 2) - y (k + 1)‖ ^ 2 with hd
  have hstep : ∀ k, a (k + 1) ≤ a k - c * d k := by
    intro k
    have h := E (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    simp only [ha, hd]
    linarith
  have hnn : ∀ k, ‖x (k + 1) - z‖ ^ 2 ≤ a k := by
    intro k
    have h1 : 0 ≤ inner ℝ (F z) (x k - z) := hz.2 _ (xC k)
    have h2 : 0 ≤ 2 * lam k * (1 + tau k) := by
      have := inv k; have := mul_nonneg this.1 (by linarith [this.2] : (0:ℝ) ≤ 1 + tau k)
      linarith
    simp only [ha]
    nlinarith [mul_nonneg h2 h1, sq_nonneg ‖x (k + 1) - y k‖]
  have hd0 : ∀ k, 0 ≤ d k := fun k => by simp only [hd]; positivity
  have hsum : ∀ n, a n + c * ∑ i ∈ Finset.range n, d i ≤ a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ]; linarith [hstep m]
  have hmono : ∀ n, a n ≤ a 0 := fun n => by
    have := hsum n
    have : 0 ≤ c * ∑ i ∈ Finset.range n, d i :=
      mul_nonneg hcpos.le (Finset.sum_nonneg fun i _ => hd0 i)
    linarith
  have hsd : Summable d := by
    refine summable_of_sum_range_le hd0 (c := a 0 / c) fun n => ?_
    rw [le_div_iff₀ hcpos]
    have := hsum n
    have := le_trans (sq_nonneg _) (hnn n)
    linarith
  have hdt := hsd.tendsto_atTop_zero
  have sq_to : ∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) → (∀ k, f k ^ 2 ≤ d k) →
      Filter.Tendsto f Filter.atTop (nhds 0) := by
    intro f hf0 hfd
    have hs : Filter.Tendsto (fun k => Real.sqrt (d k)) Filter.atTop (nhds 0) := by
      simpa using hdt.sqrt
    refine squeeze_zero hf0 (fun k => ?_) hs
    calc f k = Real.sqrt (f k ^ 2) := (Real.sqrt_sq (hf0 k)).symm
      _ ≤ Real.sqrt (d k) := Real.sqrt_le_sqrt (hfd k)
  have T1 : Filter.Tendsto (fun k => ‖x (k + 2) - y (k + 1)‖) Filter.atTop (nhds 0) :=
    sq_to _ (fun k => norm_nonneg _) fun k => by simp only [hd]; nlinarith [sq_nonneg ‖x (k + 1) - y (k + 1)‖]
  have T2 : Filter.Tendsto (fun k => ‖x (k + 1) - y (k + 1)‖) Filter.atTop (nhds 0) :=
    sq_to _ (fun k => norm_nonneg _) fun k => by simp only [hd]; nlinarith [sq_nonneg ‖x (k + 2) - y (k + 1)‖]
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall z]
    refine ⟨max ‖x 0 - z‖ (1 + a 0), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    cases n with
    | zero => exact le_max_left _ _
    | succ k =>
      refine le_trans ?_ (le_max_right _ _)
      nlinarith [hnn k, hmono k, sq_nonneg (‖x (k + 1) - z‖ - 1)]
  · exact (Filter.tendsto_add_atTop_iff_nat 1).1 T1
  · refine (Filter.tendsto_add_atTop_iff_nat 1).1 ?_
    have hs := T1.add T2
    rw [add_zero] at hs
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hs
    calc ‖x (k + 1 + 1) - x (k + 1)‖
        = ‖(x (k + 2) - y (k + 1)) - (x (k + 1) - y (k + 1))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
