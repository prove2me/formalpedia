-- Prove2me | solution 1 for PolymerEndpoint.Atomic.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T10:36:50.034912+00:00
-- url     : https://prove2.me/submissions/d4946ff2-ab9e-4437-bc9b-0997509364dd

import Definitions.hex_37.hex_48.Def_PolymerEndpoint_Atomic_Partitioned

open Finset

namespace PolymerEndpoint.Atomic.L23Aux
open PolymerEndpoint.Atomic

variable {d : ℕ}

lemma closeLt_iff (m : ℕ) (u v : Cell d) :
    closeLt m u v ↔ ∃ z, diffOpt u v = some z ∧ l1 z < m := by
  unfold closeLt diffOpt
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, by simp [h1], h2⟩
  · rintro ⟨z, hz, h⟩
    split_ifs at hz with h1
    · simp only [Option.some.injEq] at hz
      subst hz
      exact ⟨h1, h⟩

lemma closeLt_congr {m : ℕ} {a b u v : Cell d} (h : diffOpt a b = diffOpt u v) :
    closeLt m a b ↔ closeLt m u v := by
  rw [closeLt_iff, closeLt_iff, h]

lemma closeLt_mono {m m' : ℕ} (hm : m ≤ m') {u v : Cell d} (h : closeLt m u v) :
    closeLt m' u v :=
  ⟨h.1, lt_of_lt_of_le h.2 hm⟩

lemma injOn_of_iso {A : Finset (Cell d)} {φ : Cell d → Cell d} {m : ℕ}
    (h : IsIsoDeg A φ m) : Set.InjOn φ A := by
  intro u hu v hv huv
  have hc : closeLt m (φ u) (φ v) := ⟨by rw [huv], by simp [huv, l1]; exact h.1⟩
  have := h.2 u hu v hv (Or.inr hc)
  rw [huv] at this
  unfold diffOpt at this
  simp only [if_true, sub_self] at this
  split_ifs at this with h1
  · simp only [Option.some.injEq] at this
    exact Prod.ext h1 (sub_eq_zero.mp this.symm)

lemma iso_comp {A₁ A₂ : Finset (Cell d)} {φ₁ φ₂ : Cell d → Cell d} {m₁ m₂ : ℕ}
    (h₁ : IsIsoDeg A₁ φ₁ m₁) (h₂ : IsIsoDeg A₂ φ₂ m₂)
    [DecidablePred (fun u => φ₁ u ∈ A₂)] :
    IsIsoDeg (A₁.filter (fun u => φ₁ u ∈ A₂)) (φ₂ ∘ φ₁) (min m₁ m₂) := by
  refine ⟨le_min h₁.1 h₂.1, ?_⟩
  intro u hu v hv hc
  simp only [mem_filter] at hu hv
  have key1 := h₁.2 u hu.1 v hv.1
  have key2 := h₂.2 _ hu.2 _ hv.2
  simp only [Function.comp] at hc ⊢
  rcases hc with hc | hc
  · have e1 := key1 (Or.inl (closeLt_mono (min_le_left _ _) hc))
    have : closeLt m₂ (φ₁ u) (φ₁ v) := closeLt_mono (min_le_right _ _) ((closeLt_congr e1).2 hc)
    rw [key2 (Or.inl this), e1]
  · have e2 := key2 (Or.inr (closeLt_mono (min_le_right _ _) hc))
    have : closeLt m₁ (φ₁ u) (φ₁ v) := closeLt_mono (min_le_left _ _) ((closeLt_congr e2).1 hc)
    rw [e2, key1 (Or.inr this)]

lemma tsum_compl {F : Cell d → ℝ} (hF : Summable F) (A : Finset (Cell d))
    [DecidablePred (· ∈ A)] :
    (∑' u, if u ∈ A then 0 else F u) = (∑' u, F u) - ∑ u ∈ A, F u := by
  have h1 : (fun u => if u ∈ A then 0 else F u) = fun u => F u - if u ∈ A then F u else 0 := by
    funext u; split_ifs <;> simp
  have hs : Summable (fun u => if u ∈ A then F u else 0) :=
    summable_of_ne_finset_zero (s := A) (fun u hu => if_neg hu)
  rw [h1, hF.tsum_sub hs]
  congr 1
  rw [tsum_eq_sum (s := A) (fun u hu => if_neg hu)]
  exact sum_congr rfl (fun u hu => if_pos hu)

lemma le_one (f : PSM d) (u : Cell d) : f.toFun u ≤ 1 :=
  (f.summable.le_tsum u (fun j _ => f.nonneg j)).trans f.mass_le

lemma sq_summable (f : PSM d) : Summable (fun u => f.toFun u ^ 2) :=
  f.summable.of_nonneg_of_le (fun u => sq_nonneg _)
    (fun u => by nlinarith [f.nonneg u, le_one f u])

lemma dPhi_eq (f g : PSM d) (A : Finset (Cell d)) (φ : Cell d → Cell d) (m : ℕ)
    (hinj : Set.InjOn φ A) :
    dPhi f g A φ m = 2 * ∑ u ∈ A, |f.toFun u - g.toFun (φ u)| +
      ((∑' u, f.toFun u ^ 2) - ∑ u ∈ A, f.toFun u ^ 2) +
      ((∑' u, g.toFun u ^ 2) - ∑ u ∈ A, g.toFun (φ u) ^ 2) + (1 / 2 : ℝ) ^ m := by
  classical
  unfold dPhi
  rw [tsum_compl (sq_summable f) A, tsum_compl (sq_summable g) (A.image φ), sum_image hinj]

lemma dPhi_nonneg (f g : PSM d) (A : Finset (Cell d)) (φ : Cell d → Cell d) (m : ℕ) :
    0 ≤ dPhi f g A φ m := by
  classical
  unfold dPhi
  have h1 : 0 ≤ ∑ u ∈ A, |f.toFun u - g.toFun (φ u)| := sum_nonneg (fun _ _ => abs_nonneg _)
  have h2 : 0 ≤ ∑' u, (if u ∈ A then 0 else f.toFun u ^ 2) :=
    tsum_nonneg (fun _ => by split_ifs <;> positivity)
  have h3 : 0 ≤ ∑' u, (if u ∈ A.image φ then 0 else g.toFun u ^ 2) :=
    tsum_nonneg (fun _ => by split_ifs <;> positivity)
  have h4 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  linarith

lemma sq_diff_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a ^ 2 - b ^ 2 ≤ 2 * |a - b| := by
  have h1 : (a - b) * (a + b) ≤ |a - b| * (a + b) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h2 : 0 ≤ |a - b| * (2 - (a + b)) := mul_nonneg (abs_nonneg _) (by linarith)
  nlinarith

lemma core (f g h : Cell d → ℝ) (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1)
    (hg0 : ∀ u, 0 ≤ g u) (hg1 : ∀ u, g u ≤ 1) (hh0 : ∀ u, 0 ≤ h u) (hh1 : ∀ u, h u ≤ 1)
    (A₁ A₂ : Finset (Cell d)) (φ₁ φ₂ : Cell d → Cell d) (hinj : Set.InjOn φ₁ A₁)
    [DecidableEq (Cell d)] :
    ∑ u ∈ A₁.filter (fun u => φ₁ u ∈ A₂),
        (2 * |f u - h (φ₂ (φ₁ u))| - f u ^ 2 - h (φ₂ (φ₁ u)) ^ 2) ≤
      ∑ u ∈ A₁, (2 * |f u - g (φ₁ u)| - f u ^ 2 - g (φ₁ u) ^ 2) +
      ∑ v ∈ A₂, (2 * |g v - h (φ₂ v)| - g v ^ 2 - h (φ₂ v) ^ 2) +
      2 * ∑ v ∈ A₂ ∪ A₁.image φ₁, g v ^ 2 := by
  set A := A₁.filter (fun u => φ₁ u ∈ A₂) with hAdef
  set A' := A₁.filter (fun u => φ₁ u ∉ A₂)
  set B' := A₂.filter (· ∉ A₁.image φ₁)
  set P : Cell d → ℝ := fun u => 2 * |f u - g (φ₁ u)| - f u ^ 2 - g (φ₁ u) ^ 2 with hP
  set Q : Cell d → ℝ := fun v => 2 * |g v - h (φ₂ v)| - g v ^ 2 - h (φ₂ v) ^ 2 with hQ
  have hA1 : ∑ u ∈ A₁, P u = ∑ u ∈ A, P u + ∑ u ∈ A', P u :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have himg : A₂.filter (· ∈ A₁.image φ₁) = A.image φ₁ := by
    ext v
    simp only [mem_filter, mem_image, hAdef]
    constructor
    · rintro ⟨hv, u, hu, rfl⟩; exact ⟨u, ⟨hu, hv⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hv⟩, rfl⟩; exact ⟨hv, u, hu, rfl⟩
  have hinjA : Set.InjOn φ₁ A := hinj.mono (by intro u hu; exact (mem_filter.mp hu).1)
  have hA2 : ∑ v ∈ A₂, Q v = ∑ u ∈ A, Q (φ₁ u) + ∑ v ∈ B', Q v := by
    rw [← sum_filter_add_sum_filter_not A₂ (· ∈ A₁.image φ₁), himg, sum_image hinjA]
  have hB : ∑ v ∈ A₂ ∪ A₁.image φ₁, g v ^ 2 =
      ∑ v ∈ B', g v ^ 2 + (∑ u ∈ A, g (φ₁ u) ^ 2 + ∑ u ∈ A', g (φ₁ u) ^ 2) := by
    have : A₂ ∪ A₁.image φ₁ = B' ∪ A₁.image φ₁ := by
      ext v; simp only [B', mem_union, mem_filter]; tauto
    rw [this, sum_union (disjoint_left.2 fun v hv hv' => (mem_filter.1 (show v ∈ B' from hv)).2 hv'),
      sum_image hinj, ← sum_filter_add_sum_filter_not A₁ (fun u => φ₁ u ∈ A₂)]
  rw [hA1, hA2, hB]
  have t1 : ∑ u ∈ A, (2 * |f u - h (φ₂ (φ₁ u))| - f u ^ 2 - h (φ₂ (φ₁ u)) ^ 2) ≤
      ∑ u ∈ A, (P u + Q (φ₁ u) + 2 * g (φ₁ u) ^ 2) :=
    sum_le_sum fun u _ => by
      simp only [hP, hQ]
      linarith [abs_sub_le (f u) (g (φ₁ u)) (h (φ₂ (φ₁ u)))]
  have t2 : 0 ≤ ∑ u ∈ A', (P u + 2 * g (φ₁ u) ^ 2) :=
    sum_nonneg fun u _ => by
      simp only [hP]
      linarith [sq_diff_le (hf0 u) (hf1 u) (hg0 (φ₁ u)) (hg1 (φ₁ u))]
  have t3 : 0 ≤ ∑ v ∈ B', (Q v + 2 * g v ^ 2) :=
    sum_nonneg fun v _ => by
      simp only [hQ]
      linarith [sq_diff_le (hh0 (φ₂ v)) (hh1 (φ₂ v)) (hg0 v) (hg1 v),
        abs_sub_comm (g v) (h (φ₂ v))]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at t1
  rw [sum_add_distrib, ← mul_sum] at t2 t3
  linarith

lemma bound (f g h : PSM d) (A₁ A₂ : Finset (Cell d)) (φ₁ φ₂ : Cell d → Cell d) (m₁ m₂ : ℕ)
    (h₁ : IsIsoDeg A₁ φ₁ m₁) (h₂ : IsIsoDeg A₂ φ₂ m₂) [DecidableEq (Cell d)] :
    dPhi f h (A₁.filter (fun u => φ₁ u ∈ A₂)) (φ₂ ∘ φ₁) (min m₁ m₂) ≤
      dPhi f g A₁ φ₁ m₁ + dPhi g h A₂ φ₂ m₂ := by
  have hc := iso_comp h₁ h₂
  rw [dPhi_eq _ _ _ _ _ (injOn_of_iso hc), dPhi_eq _ _ _ _ _ (injOn_of_iso h₁),
    dPhi_eq _ _ _ _ _ (injOn_of_iso h₂)]
  have hcore := core f.toFun g.toFun h.toFun f.nonneg (le_one f) g.nonneg (le_one g)
    h.nonneg (le_one h) A₁ A₂ φ₁ φ₂ (injOn_of_iso h₁)
  simp only [sum_sub_distrib, ← mul_sum] at hcore
  have hS : ∑ v ∈ A₂ ∪ A₁.image φ₁, g.toFun v ^ 2 ≤ ∑' v, g.toFun v ^ 2 :=
    (sq_summable g).sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hpow : (1 / 2 : ℝ) ^ (min m₁ m₂) ≤ (1 / 2 : ℝ) ^ m₁ + (1 / 2 : ℝ) ^ m₂ := by
    rcases le_total m₁ m₂ with hm | hm
    · rw [min_eq_left hm]; have : (0:ℝ) ≤ (1/2) ^ m₂ := by positivity
      linarith
    · rw [min_eq_right hm]; have : (0:ℝ) ≤ (1/2) ^ m₁ := by positivity
      linarith
  simp only [Function.comp]
  linarith

theorem main (f g h : PSM d) : dist f h ≤ dist f g + dist g h := by
  classical
  have hne : Nonempty {p : Finset (Cell d) × (Cell d → Cell d) × ℕ //
      IsIsoDeg p.1 p.2.1 p.2.2} := ⟨⟨(∅, id, 1), le_refl _, by simp⟩⟩
  have hbdd : ∀ f g : PSM d, BddBelow (Set.range fun p : {p : Finset (Cell d) ×
      (Cell d → Cell d) × ℕ // IsIsoDeg p.1 p.2.1 p.2.2} =>
        dPhi f g p.1.1 p.1.2.1 p.1.2.2) :=
    fun f g => ⟨0, by rintro _ ⟨p, rfl⟩; exact dPhi_nonneg _ _ _ _ _⟩
  have key : ∀ p₁ p₂ : {p : Finset (Cell d) × (Cell d → Cell d) × ℕ //
      IsIsoDeg p.1 p.2.1 p.2.2},
      dist f h ≤ dPhi f g p₁.1.1 p₁.1.2.1 p₁.1.2.2 + dPhi g h p₂.1.1 p₂.1.2.1 p₂.1.2.2 := by
    intro p₁ p₂
    exact (ciInf_le (hbdd f h) ⟨(p₁.1.1.filter (fun u => p₁.1.2.1 u ∈ p₂.1.1),
      p₂.1.2.1 ∘ p₁.1.2.1, min p₁.1.2.2 p₂.1.2.2), iso_comp p₁.2 p₂.2⟩).trans
      (bound f g h _ _ _ _ _ _ p₁.2 p₂.2)
  have h1 : ∀ p₂ : {p : Finset (Cell d) × (Cell d → Cell d) × ℕ //
      IsIsoDeg p.1 p.2.1 p.2.2}, dist f h - dPhi g h p₂.1.1 p₂.1.2.1 p₂.1.2.2 ≤ dist f g :=
    fun p₂ => le_ciInf fun p₁ => by linarith [key p₁ p₂]
  have h2 : dist f h - dist f g ≤ dist g h := le_ciInf fun p₂ => by linarith [h1 p₂]
  linarith

end PolymerEndpoint.Atomic.L23Aux

theorem solution {d : ℕ} (hd : 1 ≤ d) (f g h : PolymerEndpoint.Atomic.PSM d) :
    PolymerEndpoint.Atomic.dist f h ≤
      PolymerEndpoint.Atomic.dist f g + PolymerEndpoint.Atomic.dist g h :=
  PolymerEndpoint.Atomic.L23Aux.main f g h
