-- Prove2me | solution 1 for LowRankMisspec.RankOne.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:07:40.709356+00:00
-- url     : https://prove2.me/submissions/1e9bc5a2-8313-475d-be0a-f84a070d297f

import Mathlib
import Definitions.hex_b5.hex_86.Def_LowRankMisspec_RankOne_Laws
import Definitions.hex_d7.hex_d9.Def_LowRankMisspec_RankOne_Divergences

open Real Set
open LowRankMisspec.RankOne

namespace Eq5Aux

lemma F_deriv (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => Real.log u - (5*u^2 - 4*u - 1) / (2*u^2 + 4*u))
      ((u-1)^3 / (u^2*(u+2)^2)) u := by
  have h1 : (2*u^2 + 4*u) ≠ 0 := by positivity
  have hd : HasDerivAt (fun u : ℝ => (5*u^2 - 4*u - 1) / (2*u^2 + 4*u))
      (((10*u - 4) * (2*u^2+4*u) - (5*u^2 - 4*u - 1) * (4*u+4)) / (2*u^2+4*u)^2) u := by
    have a : HasDerivAt (fun u : ℝ => 5*u^2 - 4*u - 1) (10*u - 4) u := by
      have := ((hasDerivAt_pow 2 u).const_mul 5).sub ((hasDerivAt_id u).const_mul 4) |>.sub_const 1
      simp only [Pi.sub_apply, Pi.add_apply, id] at this
      exact this.congr_deriv (by norm_num; ring)
    have b : HasDerivAt (fun u : ℝ => 2*u^2 + 4*u) (4*u + 4) u := by
      have := ((hasDerivAt_pow 2 u).const_mul 2).add ((hasDerivAt_id u).const_mul 4)
      simp only [Pi.sub_apply, Pi.add_apply, id] at this
      exact this.congr_deriv (by norm_num; ring)
    exact a.div b h1
  refine ((Real.hasDerivAt_log hu.ne').sub hd).congr_deriv ?_
  have h2 : u + 2 ≠ 0 := by positivity
  have h3 : 2 * u ^ 2 + 4 * u = 2 * u * (u + 2) := by ring
  rw [h3]
  field_simp
  ring

lemma F_nonneg (u : ℝ) (hu : 0 < u) :
    (5*u^2 - 4*u - 1) / (2*u^2 + 4*u) ≤ Real.log u := by
  set F := fun u : ℝ => Real.log u - (5*u^2 - 4*u - 1) / (2*u^2 + 4*u) with hF
  have hF1 : F 1 = 0 := by simp [hF]; norm_num
  have cont : ContinuousOn F (Ioi 0) := fun x hx =>
    (F_deriv x hx).continuousAt.continuousWithinAt
  suffices 0 ≤ F u by simp only [hF] at this; linarith
  rcases le_total 1 u with h | h
  · have mono : MonotoneOn F (Ici 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (cont.mono (fun x (hx : 1 ≤ x) => show (0:ℝ) < x by linarith))
        (fun x hx => (F_deriv x (by simp at hx; linarith)).hasDerivWithinAt)
      intro x hx
      simp at hx
      have : 0 ≤ x - 1 := by linarith
      positivity
    have := mono (show (1:ℝ) ∈ Ici 1 from Set.mem_Ici.2 le_rfl) h h
    linarith
  · have anti : AntitoneOn F (Ioc 0 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
        (cont.mono (fun x hx => hx.1))
        (fun x hx => (F_deriv x (by simp at hx; linarith)).hasDerivWithinAt)
      intro x hx
      simp at hx
      have : (x - 1)^3 ≤ 0 := by
        have : x - 1 ≤ 0 := by linarith
        nlinarith [sq_nonneg (x-1)]
      exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
    have := anti ⟨hu, h⟩ ⟨one_pos, le_rfl⟩ h
    linarith

lemma pinsker_pt (u : ℝ) (hu : 0 ≤ u) :
    3*(u-1)^2 ≤ 2*(u+2)*(u*Real.log u + 1 - u) := by
  rcases hu.eq_or_lt with h | h
  · subst h; simp; norm_num
  have := F_nonneg u h
  rw [div_le_iff₀ (by positivity)] at this
  nlinarith

lemma pinsker_law {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) (hp : IsLaw p) (hq : IsLaw q)
    (hac : ∀ x, q x = 0 → p x = 0) :
    (l1 p q)^2 ≤ 2 * ∑ x, p x * Real.log (p x / q x) := by
  classical
  set s := Finset.univ.filter (fun x => 0 < q x) with hs
  have hout : ∀ x, x ∉ s → q x = 0 ∧ p x = 0 := by
    intro x hx
    have : q x = 0 := by
      simp [hs] at hx; exact le_antisymm hx (hq.1 x)
    exact ⟨this, hac x this⟩
  have hsum : ∀ f : Ω → ℝ, (∀ x, q x = 0 → p x = 0 → f x = 0) → ∑ x ∈ s, f x = ∑ x, f x := by
    intro f hf
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    exact hf x (hout x hx).1 (hout x hx).2
  have hl1 : l1 p q = ∑ x ∈ s, |p x - q x| := by
    unfold l1; rw [hsum]; intro x h1 h2; simp [h1, h2]
  have h3 : ∑ x ∈ s, (p x + 2 * q x) = 3 := by
    rw [hsum (fun x => p x + 2 * q x) (by intro x h1 h2; simp [h1, h2]),
      Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]; norm_num
  have hcs := Finset.sq_sum_div_le_sum_sq_div s (fun x => |p x - q x|)
    (g := fun x => p x + 2 * q x) (by
      intro x hx; simp [hs] at hx; have := hp.1 x; linarith)
  rw [h3] at hcs
  have hpt : ∀ x ∈ s, |p x - q x| ^ 2 / (p x + 2 * q x) ≤
      (2/3) * (p x * Real.log (p x / q x) + q x - p x) := by
    intro x hx
    simp [hs] at hx
    have hpx := hp.1 x
    have key := pinsker_pt (p x / q x) (div_nonneg hpx hx.le)
    rw [div_le_iff₀ (by linarith), sq_abs]
    have e1 : p x / q x * q x = p x := div_mul_cancel₀ _ hx.ne'
    have : q x ^ 2 * (3 * (p x / q x - 1) ^ 2) ≤
        q x ^ 2 * (2 * (p x / q x + 2) * (p x / q x * Real.log (p x / q x) + 1 - p x / q x)) :=
      mul_le_mul_of_nonneg_left key (by positivity)
    have l : q x ^ 2 * (3 * (p x / q x - 1) ^ 2) = 3 * (p x - q x)^2 := by
      field_simp
    have r : q x ^ 2 * (2 * (p x / q x + 2) * (p x / q x * Real.log (p x / q x) + 1 - p x / q x))
        = 2 * (p x + 2 * q x) * (p x * Real.log (p x / q x) + q x - p x) := by
      field_simp
    rw [l, r] at this
    nlinarith
  have hb := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hsum (fun x => p x * Real.log (p x / q x)) (by intro x h1 h2; simp [h2]),
    hsum q (by intro x h1 h2; simp [h1]), hsum p (by intro x h1 h2; simp [h2]), hp.2, hq.2] at hb
  rw [hl1]
  have := le_trans hcs hb
  linarith

lemma kl_le_chi {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) (hp : IsLaw p) (hq : IsLaw q)
    (hac : ∀ x, q x = 0 → p x = 0) :
    ∑ x, p x * Real.log (p x / q x) ≤ ∑ x, (if 0 < q x then (p x - q x) ^ 2 / q x else 0) := by
  have hpt : ∀ x, p x * Real.log (p x / q x) ≤
      (if 0 < q x then (p x - q x) ^ 2 / q x else 0) + (p x - q x) := by
    intro x
    have hpx := hp.1 x
    split_ifs with h
    · rcases hpx.eq_or_lt with h0 | h0
      · rw [← h0]; simp; rw [le_div_iff₀ h]; nlinarith
      · have hl := Real.log_le_sub_one_of_pos (div_pos h0 h)
        have : p x * Real.log (p x / q x) ≤ p x * (p x / q x - 1) :=
          mul_le_mul_of_nonneg_left hl hpx
        have e : p x * (p x / q x - 1) = (p x - q x) ^ 2 / q x + (p x - q x) := by
          field_simp; ring
        linarith
    · have hq0 : q x = 0 := le_antisymm (not_lt.1 h) (hq.1 x)
      simp [hq0, hac x hq0]
  have := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpt x)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2] at this
  simpa using this

lemma prodLaw_isLaw {σ T : ℕ} (p : Fin T → Fin σ → ℝ) (hp : ∀ t, IsLaw (p t)) :
    IsLaw (prodLaw p) := by
  refine ⟨fun x => Finset.prod_nonneg (fun t _ => (hp t).1 _), ?_⟩
  unfold prodLaw
  rw [← Fintype.prod_sum]
  simp [fun t => (hp t).2]

lemma marg_prod {σ T : ℕ} (p : Fin T → Fin σ → ℝ) (hp : ∀ t, IsLaw (p t)) (t : Fin T)
    (g : Fin σ → ℝ) :
    ∑ x : Str σ T, prodLaw p x * g (x t) = ∑ a, p t a * g a := by
  classical
  have h := Fintype.prod_sum (fun s a => p s a * (if s = t then g a else 1))
  have lhs : ∏ s, ∑ a, p s a * (if s = t then g a else 1) = ∑ a, p t a * g a := by
    have : ∀ s, ∑ a, p s a * (if s = t then g a else 1) =
        if s = t then ∑ a, p t a * g a else 1 := by
      intro s
      split_ifs with hst
      · subst hst; rfl
      · simp [(hp s).2]
    simp only [this]
    simp
  rw [lhs] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  unfold prodLaw
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite_eq']
  simp

lemma kl_prod {σ T : ℕ} (p r : Fin T → Fin σ → ℝ) (hp : ∀ t, IsLaw (p t))
    (hac : ∀ t a, r t a = 0 → p t a = 0) :
    ∑ x, prodLaw p x * Real.log (prodLaw p x / prodLaw r x) =
      ∑ t, ∑ a, p t a * Real.log (p t a / r t a) := by
  have step1 : ∀ x, prodLaw p x * Real.log (prodLaw p x / prodLaw r x) =
      ∑ t, prodLaw p x * Real.log (p t (x t) / r t (x t)) := by
    intro x
    rw [← Finset.mul_sum]
    by_cases h0 : prodLaw p x = 0
    · simp [h0]
    · congr 1
      have hne : ∀ t, p t (x t) ≠ 0 := by
        intro t ht; apply h0; unfold prodLaw; exact Finset.prod_eq_zero (Finset.mem_univ t) ht
      have hne' : ∀ t, r t (x t) ≠ 0 := fun t ht => hne t (hac t _ ht)
      unfold prodLaw
      rw [← Finset.prod_div_distrib, Real.log_prod]
      intro t _
      exact div_ne_zero (hne t) (hne' t)
  simp_rw [step1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact marg_prod p hp t (fun a => Real.log (p t a / r t a))

end Eq5Aux

open Eq5Aux

theorem solution {σ T : ℕ} (p r : Fin T → Fin σ → ℝ) (hp : ∀ t, IsLaw (p t)) (hr : ∀ t, IsLaw (r t)) :
    ENNReal.ofReal (l1 (prodLaw p) (prodLaw r)) ≤
      (2 * ∑ t, chi2 (p t) (r t)) ^ (1 / 2 : ℝ) := by
  classical
  by_cases hall : ∀ t a, r t a = 0 → p t a = 0
  · set c : Fin T → ℝ := fun t => ∑ a, (if 0 < r t a then (p t a - r t a) ^ 2 / r t a else 0)
      with hc
    have hc0 : ∀ t, 0 ≤ c t := fun t => Finset.sum_nonneg (fun a _ => by
      split_ifs with h
      · positivity
      · exact le_rfl)
    have hchi : ∀ t, chi2 (p t) (r t) = ENNReal.ofReal (c t) := by
      intro t; unfold chi2; rw [if_pos (hall t)]
    simp_rw [hchi]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hc0 t)]
    have hS : 0 ≤ ∑ t, c t := Finset.sum_nonneg (fun t _ => hc0 t)
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    apply ENNReal.ofReal_le_ofReal
    have hl0 : 0 ≤ l1 (prodLaw p) (prodLaw r) :=
      Finset.sum_nonneg (fun x _ => abs_nonneg _)
    rw [Real.le_sqrt hl0 (by positivity)]
    have hacP : ∀ x, prodLaw r x = 0 → prodLaw p x = 0 := by
      intro x hx
      unfold prodLaw at hx ⊢
      obtain ⟨t, _, ht⟩ := Finset.prod_eq_zero_iff.1 hx
      exact Finset.prod_eq_zero (Finset.mem_univ t) (hall t _ ht)
    have h1 := pinsker_law _ _ (prodLaw_isLaw p hp) (prodLaw_isLaw r hr) hacP
    rw [kl_prod p r hp hall] at h1
    have h2 : ∑ t, ∑ a, p t a * Real.log (p t a / r t a) ≤ ∑ t, c t :=
      Finset.sum_le_sum (fun t _ => kl_le_chi _ _ (hp t) (hr t) (hall t))
    linarith
  · push Not at hall
    obtain ⟨t, a, hra, hpa⟩ := hall
    have ht : chi2 (p t) (r t) = ⊤ := by
      unfold chi2; rw [if_neg]; push Not; exact ⟨a, hra, hpa⟩
    have hsum : ∑ t, chi2 (p t) (r t) = ⊤ :=
      ENNReal.sum_eq_top.2 ⟨t, Finset.mem_univ t, ht⟩
    rw [hsum, ENNReal.mul_top (by norm_num), ENNReal.top_rpow_of_pos (by norm_num)]
    exact le_top
