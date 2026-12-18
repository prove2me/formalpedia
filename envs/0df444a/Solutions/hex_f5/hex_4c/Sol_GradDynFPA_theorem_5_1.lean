-- Prove2me | solution 1 for GradDynFPA.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:55:08.270219+00:00
-- url     : https://prove2.me/submissions/601e52a0-21d0-4813-bf6c-02f6e31bb275

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS
import Definitions.hex_d1.hex_5a.Def_GradDynFPA_fpaUtil
import Theorems.hex_49.hex_48.Thm_GradDynFPA_vgrad_gS
import Theorems.hex_2f.hex_33.Thm_GradDynFPA_lemma_4_2
import Theorems.hex_0a.hex_90.Thm_GradDynFPA_proposition_4_3
import Theorems.hex_37.hex_f0.Thm_GradDynFPA_tangentCone_criterion
import Theorems.hex_7f.hex_24.Thm_GradDynFPA_oga_aggregate_regret
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun

open GradDynFPA Finset

namespace FPA

variable {N : ℕ} (v : Fin N → ℕ)

lemma sup_ge (b : ∀ j, Fin (v j)) (j : Fin N) : (b j : ℕ) ≤ univ.sup (fun k => (b k : ℕ)) :=
  le_sup (f := fun k => (b k : ℕ)) (mem_univ j)

lemma fpa_nonneg (i : Fin N) (b : ∀ j, Fin (v j)) : 0 ≤ fpaUtil v i b := by
  unfold fpaUtil
  split_ifs
  · apply div_nonneg
    · have := (b i).2; rw [sub_nonneg]; exact_mod_cast this.le
    · exact Nat.cast_nonneg _
  · exact le_rfl

lemma win_card_pos (i : Fin N) (b : ∀ j, Fin (v j)) (h : (b i : ℕ) = univ.sup (fun j => (b j : ℕ))) :
    1 ≤ (univ.filter (fun j => (b j : ℕ) = univ.sup (fun k => (b k : ℕ)))).card :=
  card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩⟩

lemma fpa_le (i : Fin N) (b : ∀ j, Fin (v j)) : fpaUtil v i b ≤ (v i : ℝ) - (b i : ℕ) := by
  unfold fpaUtil
  have hpos : (0:ℝ) ≤ (v i : ℝ) - (b i : ℕ) := by
    have := (b i).2; rw [sub_nonneg]; exact_mod_cast this.le
  split_ifs with h
  · have hc : (1:ℝ) ≤ ((univ.filter (fun j => (b j : ℕ) = univ.sup (fun k => (b k : ℕ)))).card : ℝ) := by
      exact_mod_cast win_card_pos v i b h
    exact div_le_self hpos hc
  · exact hpos

lemma fpa_lose (i : Fin N) (b : ∀ j, Fin (v j)) (h : ∃ j, (b i : ℕ) < b j) : fpaUtil v i b = 0 := by
  unfold fpaUtil
  rw [if_neg]
  obtain ⟨j, hj⟩ := h
  have := sup_ge v b j
  omega

lemma fpa_sole (i : Fin N) (b : ∀ j, Fin (v j)) (h : ∀ j ≠ i, (b j : ℕ) < b i) :
    fpaUtil v i b = (v i : ℝ) - (b i : ℕ) := by
  have hsup : univ.sup (fun j => (b j : ℕ)) = b i := by
    apply le_antisymm
    · exact Finset.sup_le fun j _ => by
        by_cases hj : j = i
        · rw [hj]
        · exact (h j hj).le
    · exact sup_ge v b i
  have hfil : univ.filter (fun j => (b j : ℕ) = univ.sup (fun k => (b k : ℕ))) = {i} := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, hsup]
    constructor
    · intro hj; by_contra hne; have := h j hne; omega
    · rintro rfl; rfl
  unfold fpaUtil
  rw [if_pos hsup.symm, hfil, card_singleton, Nat.cast_one, div_one]

lemma fpa_tie (i : Fin N) (b : ∀ j, Fin (v j)) (hmax : ∀ j, (b j : ℕ) ≤ b i)
    (h : ∃ j ≠ i, (b j : ℕ) = b i) : fpaUtil v i b ≤ ((v i : ℝ) - (b i : ℕ)) / 2 := by
  have hsup : univ.sup (fun j => (b j : ℕ)) = b i :=
    le_antisymm (Finset.sup_le fun j _ => hmax j) (sup_ge v b i)
  obtain ⟨j, hji, hj⟩ := h
  have hcard : 2 ≤ (univ.filter (fun j => (b j : ℕ) = univ.sup (fun k => (b k : ℕ)))).card := by
    have hsub : ({i, j} : Finset (Fin N)) ⊆ univ.filter (fun j => (b j : ℕ) = univ.sup (fun k => (b k : ℕ))) := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hsup, hj]
    have := card_le_card hsub
    rwa [card_pair hji.symm] at this
  have hpos : (0:ℝ) ≤ (v i : ℝ) - (b i : ℕ) := by
    have := (b i).2; rw [sub_nonneg]; exact_mod_cast this.le
  unfold fpaUtil
  rw [if_pos hsup.symm]
  apply div_le_div_of_nonneg_left hpos (by norm_num)
  exact_mod_cast hcard

lemma fpa_max (i : Fin N) (b : ∀ j, Fin (v j)) (hmax : ∀ j, (b j : ℕ) ≤ b i) :
    ((v i : ℝ) - (b i : ℕ)) / N ≤ fpaUtil v i b := by
  have hsup : univ.sup (fun j => (b j : ℕ)) = b i :=
    le_antisymm (Finset.sup_le fun j _ => hmax j) (sup_ge v b i)
  have hpos : (0:ℝ) ≤ (v i : ℝ) - (b i : ℕ) := by
    have := (b i).2; rw [sub_nonneg]; exact_mod_cast this.le
  unfold fpaUtil
  rw [if_pos hsup.symm]
  apply div_le_div_of_nonneg_left hpos
  · exact_mod_cast win_card_pos v i b hsup.symm
  · have := card_le_univ (univ.filter (fun j => (b j : ℕ) = univ.sup (fun k => (b k : ℕ))))
    rw [Fintype.card_fin] at this
    exact_mod_cast this

end FPA

namespace SM

lemma sum_fin_gt (n ℓ : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ univ.filter (fun b : Fin n => ℓ < b.val), f b.val = ∑ k ∈ Ico (ℓ + 1) n, f k := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun k => if ℓ < k then f k else 0), ← sum_filter]
  congr 1
  ext k; simp only [mem_filter, mem_range, mem_Ico]; omega

lemma sum_fin_le (n ℓ : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ univ.filter (fun b : Fin n => b.val ≤ ℓ), f b.val = ∑ k ∈ range (min (ℓ + 1) n), f k := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun k => if k ≤ ℓ then f k else 0), ← sum_filter]
  congr 1
  ext k; simp only [mem_filter, mem_range]; omega

lemma card_fin_gt (n ℓ : ℕ) :
    ((univ.filter (fun b : Fin n => ℓ < b.val)).card : ℝ) = (n : ℝ) - ℓ - 1 ∨ n ≤ ℓ := by
  rcases le_or_gt n ℓ with h | h
  · right; exact h
  · left
    have := sum_fin_gt n ℓ (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at this
    rw [this]; push_cast [show ℓ + 1 ≤ n by omega]; ring

lemma card_fin_gt' (n ℓ : ℕ) (h : ℓ < n) :
    ((univ.filter (fun b : Fin n => ℓ < b.val)).card : ℝ) = (n : ℝ) - ℓ - 1 := by
  rcases card_fin_gt n ℓ with h' | h'
  · exact h'
  · omega

/-- `∑_{k=ℓ+1}^{n-1} (n - k) = (n-ℓ-1)(n-ℓ)/2`. -/
lemma gauss (ℓ : ℕ) : ∀ n, ℓ < n → ∑ k ∈ Ico (ℓ + 1) n, ((n : ℝ) - k) = ((n : ℝ) - ℓ - 1) * ((n : ℝ) - ℓ) / 2 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | h
    · rw [sum_Ico_succ_top (by omega)]
      have : ∑ k ∈ Ico (ℓ + 1) n, (((n + 1 : ℕ) : ℝ) - k) =
          ∑ k ∈ Ico (ℓ + 1) n, (((n : ℝ) - k) + 1) := sum_congr rfl fun k _ => by push_cast; ring
      rw [this, sum_add_distrib, ih h, sum_const, Nat.card_Ico]
      have hc : ((n - (ℓ + 1) : ℕ) : ℝ) = (n : ℝ) - ℓ - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [nsmul_eq_mul, mul_one, hc]
      push_cast
      ring
    · subst h; simp

end SM

namespace RT

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

lemma shift (x : Profile A) (i : ι) (b b' : A i) (f : (∀ j, A j) → ℝ) :
    ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b),
        (∏ j ∈ univ.erase i, x j (a j)) * f (Function.update a i b') =
      ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b'),
        (∏ j ∈ univ.erase i, x j (a j)) * f a := by
  refine sum_nbij' (fun a => Function.update a i b') (fun a => Function.update a i b)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp
  · intro a ha; simp
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    funext j; by_cases hj : j = i
    · subst hj; simp [ha]
    · simp [Function.update_of_ne hj]
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    funext j; by_cases hj : j = i
    · subst hj; simp [ha]
    · simp [Function.update_of_ne hj]
  · intro a _
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

lemma prod_split (x : Profile A) (i : ι) (a : ∀ j, A j) :
    (∏ j, x j (a j)) = x i (a i) * ∏ j ∈ univ.erase i, x j (a j) :=
  (mul_prod_erase univ _ (mem_univ i)).symm

/-- Expanding a multilinear sum along player `i`'s mixed strategy. -/
lemma expand (x : Profile A) (i : ι) (b0 : A i) (Φ : (∀ j, A j) → ℝ) :
    ∑ a : (∀ j, A j), (∏ j, x j (a j)) * Φ a =
      ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b0), (∏ j ∈ univ.erase i, x j (a j)) *
        ∑ b, x i b * Φ (Function.update a i b) := by
  rw [← sum_fiberwise (s := univ) (g := fun a : (∀ j, A j) => a i)]
  have : ∀ b : A i, ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b), (∏ j, x j (a j)) * Φ a =
      x i b * ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b0),
        (∏ j ∈ univ.erase i, x j (a j)) * Φ (Function.update a i b) := by
    intro b
    rw [shift x i b0 b Φ, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [prod_split x i a, (mem_filter.1 ha).2]; ring
  simp only [this]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma vgrad_hS {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (y : α → ℝ) (a : α) :
    vgrad (hS S) y a = if a ∈ S then -y a else (1 - ∑ b ∈ univ \ S, y b) / ((univ \ S).card : ℝ) := by
  have hfun : gS S 0 = hS S := by funext z; simp [gS]
  have := (vgrad_gS S 0 y).2 a
  rw [hfun] at this
  rw [this]; simp

lemma differentiable_hS {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (y : α → ℝ) : DifferentiableAt ℝ (hS S) y := by
  have hfun : gS S 0 = hS S := by funext z; simp [gS]
  rw [← hfun]; exact (vgrad_gS S 0 y).1

/-- Equation (10): the rate of change of the quadratic potential `hˢ`. -/
lemma rate_hS (u : ι → (∀ i, A i) → ℝ) (i : ι) (S : Finset (A i)) (x : Profile A)
    (hx : x ∈ mixedProfiles A) :
    dotp (vgrad (hS S) (x i)) (utilGrad u i x) =
      ∑ a : (∀ j, A j), (∏ j, x j (a j)) * (if a i ∈ S then
        (∑ a' ∈ univ \ S, u i (Function.update a i a')) / ((univ \ S).card : ℝ) - u i a else 0) := by
  set σ := ∑ b ∈ S, x i b with hσ
  set m : ℝ := ((univ \ S).card : ℝ) with hm
  set U := utilGrad u i x with hU
  have hσ' : 1 - ∑ b ∈ univ \ S, x i b = σ := by
    have := sum_sdiff (subset_univ S) (f := x i)
    rw [(hx i).2] at this; linarith
  have hL : dotp (vgrad (hS S) (x i)) U = -∑ b ∈ S, x i b * U b + (σ / m) * ∑ b ∈ univ \ S, U b := by
    unfold dotp
    simp only [vgrad_hS, hσ']
    rw [← sum_sdiff (subset_univ S), add_comm, mul_sum, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun b hb => by rw [if_pos hb]; ring
    · exact sum_congr rfl fun b hb => by rw [if_neg (mem_sdiff.1 hb).2]
  rw [hL]
  -- the right-hand side, fibre by fibre over player i's action
  rw [← sum_fiberwise (s := univ) (g := fun a : (∀ j, A j) => a i)]
  have hfib : ∀ b : A i, ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b), (∏ j, x j (a j)) *
      (if a i ∈ S then (∑ a' ∈ univ \ S, u i (Function.update a i a')) / m - u i a else 0) =
      if b ∈ S then x i b * ((∑ a' ∈ univ \ S, U a') / m - U b) else 0 := by
    intro b
    split_ifs with hb
    · rw [sum_congr rfl (fun a ha => by rw [(mem_filter.1 ha).2, if_pos hb, prod_split x i a,
        (mem_filter.1 ha).2])]
      simp only [hU, utilGrad, mul_sub, sum_sub_distrib, sum_div, mul_sum]
      congr 1
      · rw [sum_comm]
        refine sum_congr rfl fun a' _ => ?_
        calc _ = x i b / m * ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b),
              (∏ j ∈ univ.erase i, x j (a j)) * u i (Function.update a i a') := by
                rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
          _ = x i b / m * ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = a'),
              (∏ j ∈ univ.erase i, x j (a j)) * u i a := by rw [shift x i b a' (fun a => u i a)]
          _ = _ := by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
      · exact sum_congr rfl fun a _ => by ring
    · exact sum_eq_zero fun a ha => by rw [(mem_filter.1 ha).2, if_neg hb, mul_zero]
  simp only [hfib]
  rw [← sum_filter, show univ.filter (fun b => b ∈ S) = S by ext; simp]
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, ← hσ]
  ring

end RT

namespace C52

open FPA SM

/-- Bounds on the parameters of the cubic potential at level `ℓ`. -/
lemma K_bounds {n : ℕ} (ℓ : ℕ) (hl : ℓ + 2 < n) (x2 : Fin n → ℝ) (hx2 : x2 ∈ stdSimplex ℝ (Fin n))
    (c : Fin n → ℝ)
    (hc : ∀ b : Fin n, c b = if b.val ≤ ℓ then 0 else if b.val = ℓ + 1 then 1 / 2
      else -1 / (2 * ((n : ℝ) - ℓ - 2))) :
    (1 + ∑ b ∈ univ.filter (fun b : Fin n => b.val ≤ ℓ), x2 b) / 2 ≤ 1 - ∑ b, c b * x2 b ∧
      1 - ∑ b, c b * x2 b ≤ 2 := by
  have hm : (1:ℝ) ≤ (n : ℝ) - ℓ - 2 := by
    have : ((ℓ + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hl
    push_cast at this; linarith
  have hσ : ∑ b ∈ univ.filter (fun b : Fin n => b.val ≤ ℓ), x2 b =
      ∑ b, (if b.val ≤ ℓ then x2 b else 0) := by rw [sum_filter]
  have hsum := hx2.2
  constructor
  · -- c b * x2 b ≤ (1/2) * (if b ≤ ℓ then 0 else x2 b)
    have : ∀ b, c b * x2 b ≤ (1 / 2) * (x2 b - if b.val ≤ ℓ then x2 b else 0) := by
      intro b
      have hb := hx2.1 b
      rw [hc b, neg_div]
      split_ifs with h1 h2
      · simp
      · ring_nf; exact le_refl _
      · have : 0 ≤ 1 / (2 * ((n : ℝ) - ℓ - 2)) * x2 b := by positivity
        nlinarith
    have h2 := sum_le_sum fun b (_ : b ∈ univ) => this b
    rw [← mul_sum, sum_sub_distrib, hsum, ← hσ] at h2
    linarith
  · have : ∀ b, -(1 / (2 * ((n : ℝ) - ℓ - 2))) * x2 b ≤ c b * x2 b := by
      intro b
      have hb := hx2.1 b
      rw [hc b, neg_div]
      have hpos : 0 ≤ 1 / (2 * ((n : ℝ) - ℓ - 2)) * x2 b := by positivity
      split_ifs <;> nlinarith
    have h2 := sum_le_sum fun b (_ : b ∈ univ) => this b
    rw [← mul_sum, hsum] at h2
    have : 1 / (2 * ((n : ℝ) - ℓ - 2)) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
    linarith

/-- The quadratic potential at a simplex point: `hˢ(y) = -σ²/(2m) - ½ ∑_S y²`. -/
lemma hS_val {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (y : α → ℝ)
    (hy : y ∈ stdSimplex ℝ α) :
    hS S y = -(1 / (2 * ((univ \ S).card : ℝ))) * (∑ b ∈ S, y b) ^ 2 - (1 / 2) * ∑ b ∈ S, y b ^ 2 := by
  have : 1 - ∑ b ∈ univ \ S, y b = ∑ b ∈ S, y b := by
    have := sum_sdiff (subset_univ S) (f := y); rw [hy.2] at this; linarith
  rw [hS, this]

lemma hS_bounds {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (y : α → ℝ)
    (hy : y ∈ stdSimplex ℝ α) (hm : (1:ℝ) ≤ ((univ \ S).card : ℝ)) :
    hS S y ≤ -(1 / (2 * ((univ \ S).card : ℝ))) * (∑ b ∈ S, y b) ^ 2 ∧
      -(1 / (2 * ((univ \ S).card : ℝ))) * (∑ b ∈ S, y b) ^ 2 - (1 / 2) * (∑ b ∈ S, y b) ^ 2 ≤ hS S y := by
  rw [hS_val S y hy]
  have h1 : 0 ≤ ∑ b ∈ S, y b ^ 2 := sum_nonneg fun b _ => sq_nonneg _
  have h2 : ∑ b ∈ S, y b ^ 2 ≤ (∑ b ∈ S, y b) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun b _ => hy.1 b
  constructor <;> nlinarith

lemma compl_le (n ℓ : ℕ) : univ \ univ.filter (fun b : Fin n => b.val ≤ ℓ) =
    univ.filter (fun b : Fin n => ℓ < b.val) := by
  ext b; simp only [mem_sdiff, mem_univ, mem_filter, true_and]; omega

lemma card_compl_le (n ℓ : ℕ) (h : ℓ < n) :
    ((univ \ univ.filter (fun b : Fin n => b.val ≤ ℓ)).card : ℝ) = (n : ℝ) - ℓ - 1 := by
  rw [compl_le]; exact card_fin_gt' n ℓ h

lemma k_nonneg {n : ℕ} (ℓ : ℕ) (hl : ℓ + 2 < n) (x2 : Fin n → ℝ) (hx2 : x2 ∈ stdSimplex ℝ (Fin n))
    (c : Fin n → ℝ)
    (hc : ∀ b : Fin n, c b = if b.val ≤ ℓ then 0 else if b.val = ℓ + 1 then 1 / 2
      else -1 / (2 * ((n : ℝ) - ℓ - 2))) (b' : Fin n) (hb' : ℓ < b'.val) :
    0 ≤ (1 - ∑ b, c b * x2 b) / ((n : ℝ) - ℓ - 1) - c b' *
      hS (univ.filter (fun b : Fin n => b.val ≤ ℓ)) x2 /
        ∑ b ∈ univ.filter (fun b : Fin n => b.val ≤ ℓ), x2 b := by
  set L := univ.filter (fun b : Fin n => b.val ≤ ℓ)
  set σ := ∑ b ∈ L, x2 b with hσdef
  set K := 1 - ∑ b, c b * x2 b
  have hK := K_bounds ℓ hl x2 hx2 c hc
  have hm2 : (2:ℝ) ≤ (n : ℝ) - ℓ - 1 := by
    have : ((ℓ + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hl
    push_cast at this; linarith
  have hσ0 : 0 ≤ σ := sum_nonneg fun b _ => hx2.1 b
  have hσ1 : σ ≤ 1 := by
    rw [← hx2.2]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hx2.1 b
  rcases hσ0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, sub_zero]
    exact div_nonneg (by linarith [hK.1]) (by linarith)
  have hcard : ((univ \ L).card : ℝ) = (n : ℝ) - ℓ - 1 := card_compl_le n ℓ (by omega)
  have hHb := hS_bounds L x2 hx2 (by rw [hcard]; linarith)
  rw [hcard] at hHb
  set H := hS L x2
  set m := (n : ℝ) - ℓ - 1
  have hH0 : H ≤ 0 := by
    have : 0 ≤ 1 / (2 * m) * σ ^ 2 := by positivity
    linarith [hHb.1]
  rw [hc b', if_neg (by omega)]
  split_ifs with h1
  · have : 0 ≤ -(1 / 2 * H / σ) := by
      rw [neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    have : 0 ≤ K / m := div_nonneg (by linarith [hK.1]) (by linarith)
    linarith
  · -- c b' = -1/(2(m-1))
    have hm1 : ((n : ℝ) - ℓ - 2) = m - 1 := by ring
    rw [hm1]
    have hmH : -H ≤ σ ^ 2 * (1 + m) / (2 * m) := by
      have := hHb.2
      have e : 1 / (2 * m) * σ ^ 2 + 1 / 2 * σ ^ 2 = σ ^ 2 * (1 + m) / (2 * m) := by
        field_simp <;> ring
      linarith
    have hKσ : (1 + σ) / 2 ≤ K := hK.1
    -- goal: 0 ≤ K/m - (-1/(2(m-1))) * H / σ
    have hm1pos : 0 < m - 1 := by linarith
    have key : -1 / (2 * (m - 1)) * H / σ = (-H) / (2 * (m - 1) * σ) := by
      field_simp
    rw [key]
    have h3 : (-H) / (2 * (m - 1) * σ) ≤ σ * (1 + m) / (4 * m * (m - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : -H * (4 * m * (m - 1)) ≤ σ ^ 2 * (1 + m) / (2 * m) * (4 * m * (m - 1)) :=
        mul_le_mul_of_nonneg_right hmH (by positivity)
      have e : σ ^ 2 * (1 + m) / (2 * m) * (4 * m * (m - 1)) = σ * (1 + m) * (2 * (m - 1) * σ) := by
        field_simp <;> ring
      linarith
    have h4 : σ * (1 + m) / (4 * m * (m - 1)) ≤ K / m := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have key0 : 0 ≤ 2 * (m - 1) + σ * (m - 3) := by
        by_cases h3 : 3 ≤ m
        · nlinarith
        · nlinarith [mul_nonneg (sub_nonneg.2 hσ1) (by linarith : (0:ℝ) ≤ 3 - m)]
      have hp : 0 ≤ 4 * m * (m - 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hKσ hp, mul_nonneg (by linarith : (0:ℝ) ≤ m) key0]
    linarith

lemma Q_lower {n : ℕ} (ℓ : ℕ) (hl : ℓ + 2 < n) (x2 : Fin n → ℝ) (hx2 : x2 ∈ stdSimplex ℝ (Fin n))
    (c : Fin n → ℝ)
    (hc : ∀ b : Fin n, c b = if b.val ≤ ℓ then 0 else if b.val = ℓ + 1 then 1 / 2
      else -1 / (2 * ((n : ℝ) - ℓ - 2)))
    (hpos : 0 < ∑ b ∈ univ.filter (fun b : Fin n => b.val ≤ ℓ), x2 b) :
    (1 - ∑ b, c b * x2 b) * ((n : ℝ) - ℓ) / 2 +
        (∑ b ∈ univ.filter (fun b : Fin n => b.val ≤ ℓ), x2 b) / 8 ≤
      ∑ b' ∈ univ \ univ.filter (fun b : Fin n => b.val ≤ ℓ), ((n : ℝ) - b'.val) *
        ((1 - ∑ b, c b * x2 b) / ((n : ℝ) - ℓ - 1) - c b' *
          hS (univ.filter (fun b : Fin n => b.val ≤ ℓ)) x2 /
            ∑ b ∈ univ.filter (fun b : Fin n => b.val ≤ ℓ), x2 b) := by
  set L := univ.filter (fun b : Fin n => b.val ≤ ℓ)
  set σ := ∑ b ∈ L, x2 b with hσdef
  set K := 1 - ∑ b, c b * x2 b
  set H := hS L x2
  set m := (n : ℝ) - ℓ - 1 with hmdef
  have hm2 : (2:ℝ) ≤ m := by
    have : ((ℓ + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hl
    push_cast at this; rw [hmdef]; linarith
  set c' : ℕ → ℝ := fun k => if k ≤ ℓ then 0 else if k = ℓ + 1 then 1 / 2
      else -1 / (2 * ((n : ℝ) - ℓ - 2)) with hc'
  have hsum : ∑ b' ∈ univ \ L, ((n : ℝ) - b'.val) * (K / m - c b' * H / σ) =
      ∑ k ∈ Ico (ℓ + 1) n, ((n : ℝ) - k) * (K / m - c' k * H / σ) := by
    rw [compl_le, ← sum_fin_gt n ℓ (fun k => ((n : ℝ) - k) * (K / m - c' k * H / σ))]
    exact sum_congr rfl fun b _ => by rw [hc b]
  rw [hsum]
  have h1 : ∑ k ∈ Ico (ℓ + 1) n, ((n : ℝ) - k) = m * (m + 1) / 2 := by
    rw [gauss ℓ n (by omega)]; rw [hmdef]; ring
  have h2 : ∑ k ∈ Ico (ℓ + 1) n, c' k * ((n : ℝ) - k) = m / 4 := by
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
    have hrest : ∑ k ∈ Ico (ℓ + 1 + 1) n, c' k * ((n : ℝ) - k) =
        -1 / (2 * ((n : ℝ) - ℓ - 2)) * ∑ k ∈ Ico ((ℓ + 1) + 1) n, ((n : ℝ) - k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have := (mem_Ico.1 hk).1
      simp only [hc', if_neg (show ¬ k ≤ ℓ by omega), if_neg (show k ≠ ℓ + 1 by omega)]
    rw [hrest, gauss (ℓ + 1) n (by omega)]
    simp only [hc', if_neg (show ¬ ℓ + 1 ≤ ℓ by omega), if_true]
    have hne : ((n : ℝ) - ℓ - 2) ≠ 0 := by rw [show (n : ℝ) - ℓ - 2 = m - 1 by rw [hmdef]; ring]; linarith
    push_cast
    field_simp
    rw [hmdef]; ring
  have hsplit : ∑ k ∈ Ico (ℓ + 1) n, ((n : ℝ) - k) * (K / m - c' k * H / σ) =
      K / m * ∑ k ∈ Ico (ℓ + 1) n, ((n : ℝ) - k) -
        H / σ * ∑ k ∈ Ico (ℓ + 1) n, c' k * ((n : ℝ) - k) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [hsplit, h1, h2]
  have hcard : ((univ \ L).card : ℝ) = m := card_compl_le n ℓ (by omega)
  have hHb := hS_bounds L x2 hx2 (by rw [hcard]; linarith)
  rw [hcard] at hHb
  have hHσ : σ / (2 * m) ≤ -H / σ := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    have := hHb.1
    have e : 1 / (2 * m) * σ ^ 2 = σ * σ / (2 * m) := by ring
    have : σ * σ / (2 * m) ≤ -H := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hmpos : 0 < m := by linarith
  have e1 : K / m * (m * (m + 1) / 2) = K * ((n : ℝ) - ℓ) / 2 := by
    field_simp; rw [hmdef]; ring
  rw [e1]
  have : σ / 8 ≤ -H / σ * (m / 4) := by
    have := mul_le_mul_of_nonneg_right hHσ (by positivity : 0 ≤ m / 4)
    have e : σ / (2 * m) * (m / 4) = σ / 8 := by field_simp; ring
    linarith
  have e2 : H / σ * (m / 4) = -(-H / σ * (m / 4)) := by ring
  linarith

section Core

variable {N : ℕ} (v : Fin N → ℕ) (p1 p2 : Fin N)

/-- Buyer 1's deviation value at level `ℓ` (equation (10) for `h^{{b ≤ ℓ}}`). -/
noncomputable def dev1 (ℓ : ℕ) (a : ∀ j, Fin (v j)) : ℝ :=
  if (a p1).val ≤ ℓ then
    (∑ b' ∈ univ \ univ.filter (fun b : Fin (v p1) => b.val ≤ ℓ),
        fpaUtil v p1 (Function.update a p1 b')) / ((v p1 : ℝ) - ℓ - 1) - fpaUtil v p1 a
  else 0

/-- Buyer 2's deviation value at level `ℓ` (equation (15) for the cubic potential). -/
noncomputable def dev2 (ℓ : ℕ) (K : ℝ) (k : Fin (v p2) → ℝ) (a : ∀ j, Fin (v j)) : ℝ :=
  if (a p2).val ≤ ℓ then
    ∑ b' ∈ univ \ univ.filter (fun b : Fin (v p2) => b.val ≤ ℓ),
        fpaUtil v p2 (Function.update a p2 b') * k b' - fpaUtil v p2 a * K
  else 0

lemma others_lt (hoth : ∀ j, j ≠ p1 → v j ≤ v p2) (b : ∀ j, Fin (v j)) (j : Fin N) (hj : j ≠ p1) :
    (b j : ℕ) < v p2 := lt_of_lt_of_le (b j).2 (hoth j hj)

/-- The deviation of buyer 1 to the bid `v₂ - 1` is worth at least `1/(N v₁)` on average. -/
lemma dev1_good (hN : 1 ≤ N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2)
    (hv21 : v p2 ≤ v p1) (ℓ : ℕ) (hl : ℓ + 2 < v p2) (a : ∀ j, Fin (v j))
    (ha1 : (a p1).val = ℓ) (hlose : ∃ j, (a p1 : ℕ) < a j) :
    1 / ((N : ℝ) * v p1) ≤ dev1 v p1 ℓ a := by
  unfold dev1
  rw [if_pos (by omega), fpa_lose v p1 a hlose, sub_zero]
  set e2 : Fin (v p1) := ⟨v p2 - 1, by omega⟩
  have he2 : e2 ∈ univ \ univ.filter (fun b : Fin (v p1) => b.val ≤ ℓ) := by
    simp only [mem_sdiff, mem_univ, mem_filter, true_and, e2]; omega
  have hmax : ∀ j, ((Function.update a p1 e2) j : ℕ) ≤ (Function.update a p1 e2) p1 := by
    intro j
    rw [Function.update_self]
    by_cases hj : j = p1
    · subst hj; rw [Function.update_self]
    · rw [Function.update_of_ne hj]; have := others_lt v p1 p2 hoth a j hj; simp only [e2]; omega
  have h1 := fpa_max v p1 (Function.update a p1 e2) hmax
  rw [Function.update_self] at h1
  have hge : (1:ℝ) / N ≤ fpaUtil v p1 (Function.update a p1 e2) := by
    refine le_trans ?_ h1
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [e2]
    have : ((v p2 - 1 : ℕ) : ℝ) = (v p2 : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this]
    have : (v p2 : ℝ) ≤ v p1 := by exact_mod_cast hv21
    linarith
  have hsum : fpaUtil v p1 (Function.update a p1 e2) ≤
      ∑ b' ∈ univ \ univ.filter (fun b : Fin (v p1) => b.val ≤ ℓ),
        fpaUtil v p1 (Function.update a p1 b') :=
    single_le_sum (f := fun b' => fpaUtil v p1 (Function.update a p1 b'))
      (fun b' _ => fpa_nonneg v p1 _) he2
  have hv1 : ((ℓ + 3 : ℕ) : ℝ) ≤ v p1 := by exact_mod_cast (by omega : ℓ + 3 ≤ v p1)
  push_cast at hv1
  have hm : 0 < (v p1 : ℝ) - ℓ - 1 := by linarith
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  calc 1 / ((N : ℝ) * v p1) = (1 / N) / v p1 := by rw [div_div]
    _ ≤ (1 / N) / ((v p1 : ℝ) - ℓ - 1) := by
        apply div_le_div_of_nonneg_left (by positivity) hm; linarith
    _ ≤ _ := div_le_div_of_nonneg_right (hge.trans hsum) hm.le

lemma dev1_ge (ℓ : ℕ) (hl : ℓ + 1 < v p1) (a : ∀ j, Fin (v j)) : -(v p1 : ℝ) ≤ dev1 v p1 ℓ a := by
  unfold dev1
  have hv : (0:ℝ) ≤ v p1 := Nat.cast_nonneg _
  split_ifs
  · have hm : 0 < (v p1 : ℝ) - ℓ - 1 := by
      have : ((ℓ + 2 : ℕ) : ℝ) ≤ v p1 := by exact_mod_cast hl
      push_cast at this; linarith
    have h1 : 0 ≤ (∑ b' ∈ univ \ univ.filter (fun b : Fin (v p1) => b.val ≤ ℓ),
        fpaUtil v p1 (Function.update a p1 b')) / ((v p1 : ℝ) - ℓ - 1) :=
      div_nonneg (sum_nonneg fun _ _ => fpa_nonneg v p1 _) hm.le
    have h2 := fpa_le v p1 a
    have h3 : (0:ℝ) ≤ ((a p1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · linarith

lemma avg1 (ℓ : ℕ) (hl : ℓ + 1 < v p1) (a : ∀ j, Fin (v j)) (hoth : ∀ j, j ≠ p1 → (a j : ℕ) ≤ ℓ) :
    (∑ b' ∈ univ \ univ.filter (fun b : Fin (v p1) => b.val ≤ ℓ),
        fpaUtil v p1 (Function.update a p1 b')) / ((v p1 : ℝ) - ℓ - 1) = ((v p1 : ℝ) - ℓ) / 2 := by
  have hs : ∀ b' ∈ univ \ univ.filter (fun b : Fin (v p1) => b.val ≤ ℓ),
      fpaUtil v p1 (Function.update a p1 b') = (v p1 : ℝ) - b'.val := by
    intro b' hb'
    rw [compl_le] at hb'
    have hb := (mem_filter.1 hb').2
    rw [fpa_sole v p1 _ (fun j hj => by
      rw [Function.update_self, Function.update_of_ne hj]; have := hoth j hj; omega),
      Function.update_self]
  rw [sum_congr rfl hs, compl_le, sum_fin_gt (v p1) ℓ (fun k => (v p1 : ℝ) - k), gauss ℓ _ (by omega)]
  have hm : (v p1 : ℝ) - ℓ - 1 ≠ 0 := by
    have : ((ℓ + 2 : ℕ) : ℝ) ≤ v p1 := by exact_mod_cast hl
    push_cast at this; linarith
  field_simp

lemma dev2_sum (ℓ : ℕ) (K : ℝ) (k : Fin (v p2) → ℝ) (x2 : Fin (v p2) → ℝ) (a : ∀ j, Fin (v j)) :
    ∑ b, x2 b * dev2 v p2 ℓ K k (Function.update a p2 b) =
      (∑ b ∈ univ.filter (fun b : Fin (v p2) => b.val ≤ ℓ), x2 b) *
          (∑ b' ∈ univ \ univ.filter (fun b : Fin (v p2) => b.val ≤ ℓ),
            fpaUtil v p2 (Function.update a p2 b') * k b') -
        K * ∑ b, (if b.val ≤ ℓ then x2 b * fpaUtil v p2 (Function.update a p2 b) else 0) := by
  unfold dev2
  simp only [Function.update_self, Function.update_idem]
  rw [sum_filter, sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma fin_ineq (ψ ϕ xl : ℝ) (h : ψ + ϕ + xl = 1) : 1 ≤ 2 * ψ + 2 * ϕ + 4 * xl ^ 2 := by
  nlinarith [sq_nonneg (2 * xl - 1 / 2)]

/-- **Core inequality of Proposition 5.2 (corrected constants).** Buyers other than buyer 2 bid
purely (`a`), buyer 2 mixes with `x₂`. -/
lemma core52 (hN : 2 ≤ N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2)
    (hv21 : v p2 ≤ v p1) (ℓ : ℕ) (hl : ℓ + 2 < v p2)
    (x2 : Fin (v p2) → ℝ) (hx2 : x2 ∈ stdSimplex ℝ (Fin (v p2)))
    (c : Fin (v p2) → ℝ)
    (hc : ∀ b : Fin (v p2), c b = if b.val ≤ ℓ then 0 else if b.val = ℓ + 1 then 1 / 2
      else -1 / (2 * ((v p2 : ℝ) - ℓ - 2)))
    (α β C : ℝ) (hα : α = 2 * N * v p1) (hβ : β = 2 * α * v p1 + 32)
    (hC : C = α * v p1 + 2 * β * v p1) (a : ∀ j, Fin (v j)) :
    (if (a p1).val = ℓ then 1 else 0) - C * (if (a p1).val < ℓ then 1 else 0) ≤
      ∑ b, x2 b * (α * dev1 v p1 ℓ (Function.update a p2 b) +
        β * dev2 v p2 ℓ (1 - ∑ b, c b * x2 b)
          (fun b' => (1 - ∑ b, c b * x2 b) / ((v p2 : ℝ) - ℓ - 1) - c b' *
            hS (univ.filter (fun b : Fin (v p2) => b.val ≤ ℓ)) x2 /
              ∑ b ∈ univ.filter (fun b : Fin (v p2) => b.val ≤ ℓ), x2 b)
          (Function.update a p2 b)) := by
  set L2 := univ.filter (fun b : Fin (v p2) => b.val ≤ ℓ) with hL2
  set σ := ∑ b ∈ L2, x2 b with hσdef
  set K := 1 - ∑ b, c b * x2 b with hKdef
  set k : Fin (v p2) → ℝ := fun b' => K / ((v p2 : ℝ) - ℓ - 1) - c b' * hS L2 x2 / σ with hkdef
  set T1 := ∑ b, x2 b * dev1 v p1 ℓ (Function.update a p2 b) with hT1
  set Q := ∑ b' ∈ univ \ L2, fpaUtil v p2 (Function.update a p2 b') * k b' with hQ
  set Ks := ∑ b, (if b.val ≤ ℓ then x2 b * fpaUtil v p2 (Function.update a p2 b) else 0) with hKs
  have hsplit : ∑ b, x2 b * (α * dev1 v p1 ℓ (Function.update a p2 b) +
      β * dev2 v p2 ℓ K k (Function.update a p2 b)) = α * T1 + β * (σ * Q - K * Ks) := by
    rw [← dev2_sum v p2 ℓ K k x2 a, hT1, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by ring
  rw [hsplit]
  have hx0 := hx2.1
  have hx1 : ∑ b, x2 b = 1 := hx2.2
  have hσ0 : 0 ≤ σ := sum_nonneg fun b _ => hx0 b
  have hK := K_bounds ℓ hl x2 hx2 c hc
  rw [← hσdef, ← hKdef] at hK
  have hk0 : ∀ b' ∈ univ \ L2, 0 ≤ k b' := by
    intro b' hb'
    rw [hL2, compl_le] at hb'
    exact k_nonneg ℓ hl x2 hx2 c hc b' (mem_filter.1 hb').2
  have hQ0 : 0 ≤ Q := sum_nonneg fun b' hb' => mul_nonneg (fpa_nonneg v p2 _) (hk0 b' hb')
  have hv1 : ((ℓ + 3 : ℕ) : ℝ) ≤ v p1 := by exact_mod_cast (by omega : ℓ + 3 ≤ v p1)
  have hv2 : ((ℓ + 3 : ℕ) : ℝ) ≤ v p2 := by exact_mod_cast (by omega : ℓ + 3 ≤ v p2)
  push_cast at hv1 hv2
  have hv21r : (v p2 : ℝ) ≤ v p1 := by exact_mod_cast hv21
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hupd1 : ∀ b, (Function.update a p2 b) p1 = a p1 := fun b => Function.update_of_ne h12 _ _
  have hupd2 : ∀ b, (Function.update a p2 b) p2 = b := fun b => Function.update_self _ _ _
  have hKs0 : 0 ≤ Ks := sum_nonneg fun b _ => by
    split_ifs
    · exact mul_nonneg (hx0 b) (fpa_nonneg v p2 _)
    · exact le_rfl
  rcases lt_trichotomy (a p1).val ℓ with hlt | heq | hgt
  · -- buyer 1 bids below `ℓ`: the penalty
    rw [if_neg (by omega), if_pos hlt]
    have hT1 : -(v p1 : ℝ) ≤ T1 := by
      calc -(v p1 : ℝ) = ∑ b, x2 b * (-(v p1 : ℝ)) := by rw [← sum_mul, hx1]; ring
        _ ≤ T1 := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (dev1_ge v p1 ℓ (by omega) _) (hx0 b)
    have hKs : Ks ≤ v p1 := by
      calc Ks ≤ ∑ b, x2 b * (v p1 : ℝ) := sum_le_sum fun b _ => by
            split_ifs
            · refine mul_le_mul_of_nonneg_left ?_ (hx0 b)
              have := fpa_le v p2 (Function.update a p2 b)
              have h0 : (0:ℝ) ≤ (((Function.update a p2 b) p2 : ℕ) : ℝ) := Nat.cast_nonneg _
              linarith
            · exact mul_nonneg (hx0 b) (Nat.cast_nonneg _)
        _ = v p1 := by rw [← sum_mul, hx1, one_mul]
    have hσQ : 0 ≤ σ * Q := mul_nonneg hσ0 hQ0
    have : -(2 * (v p1 : ℝ)) ≤ σ * Q - K * Ks := by nlinarith [hK.2, hK.1]
    rw [hC]
    nlinarith [mul_le_mul_of_nonneg_left hT1 hα0, mul_le_mul_of_nonneg_left this hβ0]
  · -- buyer 1 bids exactly `ℓ`
    rw [if_pos heq, if_neg (by omega)]
    by_cases hj : ∃ j, j ≠ p1 ∧ j ≠ p2 ∧ ℓ < (a j).val
    · obtain ⟨j, hj1, hj2, hjl⟩ := hj
      have hd : ∀ b, 1 / ((N : ℝ) * v p1) ≤ dev1 v p1 ℓ (Function.update a p2 b) := fun b =>
        dev1_good v p1 p2 (by omega) h12 hoth hv21 ℓ hl _ (by rw [hupd1]; exact heq)
          ⟨j, by rw [hupd1, Function.update_of_ne hj2]; omega⟩
      have hT1 : 1 / ((N : ℝ) * v p1) ≤ T1 := by
        calc 1 / ((N : ℝ) * v p1) = ∑ b, x2 b * (1 / ((N : ℝ) * v p1)) := by rw [← sum_mul, hx1, one_mul]
          _ ≤ T1 := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hd b) (hx0 b)
      have hKs : Ks = 0 := sum_eq_zero fun b _ => by
        split_ifs
        · rw [fpa_lose v p2 _ ⟨j, by rw [hupd2, Function.update_of_ne hj2]; omega⟩, mul_zero]
        · rfl
      rw [hKs, mul_zero, sub_zero]
      clear_value T1 Q σ
      have hαT : 2 ≤ α * T1 := by
        have := mul_le_mul_of_nonneg_left hT1 hα0
        have e : α * (1 / ((N : ℝ) * v p1)) = 2 := by
          have : (v p1 : ℝ) ≠ 0 := by linarith
          have : (N : ℝ) ≠ 0 := by linarith
          rw [hα]; field_simp
        linarith
      nlinarith [mul_nonneg hβ0 (mul_nonneg hσ0 hQ0)]
    · push Not at hj
      -- the three regions of buyer 2's bid
      set ψ := ∑ b, (if ℓ < b.val then x2 b else 0) with hψ
      set ϕ := ∑ b, (if b.val < ℓ then x2 b else 0) with hϕ
      set xl := ∑ b, (if b.val = ℓ then x2 b else 0) with hxl
      have hpart : ψ + ϕ + xl = 1 := by
        rw [← hx1, hψ, hϕ, hxl, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun b _ => by split_ifs <;> first | (exfalso; omega) | ring
      have hσeq : σ = ϕ + xl := by
        rw [hσdef, hL2, sum_filter, hϕ, hxl, ← sum_add_distrib]
        exact sum_congr rfl fun b _ => by split_ifs <;> first | (exfalso; omega) | ring
      have hϕ0 : 0 ≤ ϕ := sum_nonneg fun b _ => by split_ifs; exacts [hx0 b, le_rfl]
      have hψ0 : 0 ≤ ψ := sum_nonneg fun b _ => by split_ifs; exacts [hx0 b, le_rfl]
      have hxl0 : 0 ≤ xl := sum_nonneg fun b _ => by split_ifs; exacts [hx0 b, le_rfl]
      -- others (including buyer 2 when it bids at most ℓ) bid at most ℓ
      have hothb : ∀ b : Fin (v p2), b.val ≤ ℓ → ∀ j, j ≠ p1 → ((Function.update a p2 b) j : ℕ) ≤ ℓ := by
        intro b hb j hj1
        by_cases hj2 : j = p2
        · subst hj2; rw [hupd2]; exact hb
        · rw [Function.update_of_ne hj2]; exact hj j hj1 hj2
      -- buyer 1
      have hd : ∀ b, x2 b * ((if ℓ < b.val then 1 / ((N : ℝ) * v p1) else if b.val = ℓ then 0
          else -((v p1 : ℝ) / 2))) ≤ x2 b * dev1 v p1 ℓ (Function.update a p2 b) := by
        intro b
        refine mul_le_mul_of_nonneg_left ?_ (hx0 b)
        split_ifs with h1 h2
        · exact dev1_good v p1 p2 (by omega) h12 hoth hv21 ℓ hl _ (by rw [hupd1]; exact heq)
            ⟨p2, by rw [hupd1, hupd2]; omega⟩
        · unfold dev1
          rw [if_pos (by rw [hupd1]; omega), avg1 v p1 ℓ (by omega) _ (hothb b (by omega))]
          have := fpa_tie v p1 (Function.update a p2 b)
            (fun j => by
              rw [hupd1]
              by_cases hj1 : j = p1
              · subst hj1; rw [hupd1]
              · have := hothb b (by omega) j hj1; omega)
            ⟨p2, h12.symm, by rw [hupd1, hupd2]; omega⟩
          rw [hupd1, heq] at this
          linarith
        · unfold dev1
          rw [if_pos (by rw [hupd1]; omega), avg1 v p1 ℓ (by omega) _ (hothb b (by omega))]
          have := fpa_le v p1 (Function.update a p2 b)
          rw [hupd1, heq] at this
          have : (0:ℝ) ≤ ℓ := Nat.cast_nonneg _
          linarith
      have hT1 : ψ / ((N : ℝ) * v p1) - (v p1 : ℝ) / 2 * ϕ ≤ T1 := by
        refine le_trans (le_of_eq ?_) (sum_le_sum fun b _ => hd b)
        rw [hψ, hϕ, sum_div, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun b _ => ?_
        split_ifs <;> first | (exfalso; omega) | ring
      -- buyer 2
      have hKs : Ks ≤ xl * (((v p2 : ℝ) - ℓ) / 2) := by
        rw [hKs, hxl, sum_mul]
        refine sum_le_sum fun b _ => ?_
        split_ifs with h1 h2 h2
        · have := fpa_tie v p2 (Function.update a p2 b)
            (fun j => by
              rw [hupd2]
              by_cases hj1 : j = p1
              · subst hj1; rw [hupd1]; omega
              · have := hothb b h1 j hj1; omega)
            ⟨p1, h12, by rw [hupd1, hupd2]; omega⟩
          rw [hupd2] at this
          have hbl : ((b : ℕ) : ℝ) = ℓ := by exact_mod_cast h2
          rw [hbl] at this
          exact mul_le_mul_of_nonneg_left this (hx0 b)
        · rw [fpa_lose v p2 _ ⟨p1, by rw [hupd1, hupd2]; omega⟩, mul_zero, zero_mul]
        · omega
        · simp
      have hQeq : Q = ∑ b' ∈ univ \ L2, ((v p2 : ℝ) - b'.val) * k b' := by
        refine sum_congr rfl fun b' hb' => ?_
        rw [hL2, compl_le] at hb'
        have hb := (mem_filter.1 hb').2
        rw [fpa_sole v p2 _ (fun j hj2 => by
          rw [hupd2]
          by_cases hj1 : j = p1
          · subst hj1; rw [hupd1]; omega
          · rw [Function.update_of_ne hj2]; have := hj j hj1 hj2; omega), hupd2]
      have hT2 : ((v p2 : ℝ) - ℓ) * ϕ / 4 + σ ^ 2 / 8 ≤ σ * Q - K * Ks := by
        rcases hσ0.eq_or_lt with h0 | hpos
        · have hxl' : xl = 0 := by linarith
          have hϕ' : ϕ = 0 := by linarith
          rw [← h0, hϕ']
          have : K * Ks ≤ 0 := by
            have := mul_le_mul_of_nonneg_left hKs (by linarith [hK.1] : (0:ℝ) ≤ K)
            rw [hxl', zero_mul, mul_zero] at this; exact this
          nlinarith
        · have hQl := Q_lower ℓ hl x2 hx2 c hc hpos
          rw [← hσdef, ← hKdef, ← hL2] at hQl
          have hQl' : K * ((v p2 : ℝ) - ℓ) / 2 + σ / 8 ≤ Q := by rw [hQeq]; exact hQl
          have h1 := mul_le_mul_of_nonneg_left hQl' hσ0
          have h2 := mul_le_mul_of_nonneg_left hKs (by linarith [hK.1] : (0:ℝ) ≤ K)
          have h3 : (1:ℝ) / 2 * (((v p2 : ℝ) - ℓ) * ϕ) ≤ K * (((v p2 : ℝ) - ℓ) * ϕ) :=
            mul_le_mul_of_nonneg_right (by linarith [hK.1]) (mul_nonneg (by linarith) hϕ0)
          have e : σ * (K * ((v p2 : ℝ) - ℓ) / 2 + σ / 8) =
              K * (((v p2 : ℝ) - ℓ) * ϕ) / 2 + K * (xl * (((v p2 : ℝ) - ℓ) / 2)) + σ ^ 2 / 8 := by
            linear_combination (K * ((v p2 : ℝ) - ℓ) / 2) * hσeq
          linarith
      -- combine
      clear_value ψ ϕ xl T1 Q Ks k K σ
      have hcoef : 2 ≤ β * ((v p2 : ℝ) - ℓ) / 4 - α * (v p1 : ℝ) / 2 := by
        have : (1:ℝ) ≤ (v p2 : ℝ) - ℓ := by linarith
        have h1 := mul_le_mul_of_nonneg_left this hβ0
        linarith
      have hαN : α * (ψ / ((N : ℝ) * v p1)) = 2 * ψ := by
        have : (v p1 : ℝ) ≠ 0 := by linarith
        have : (N : ℝ) ≠ 0 := by linarith
        rw [hα]; field_simp
      have hA := mul_le_mul_of_nonneg_left hT1 hα0
      have hB := mul_le_mul_of_nonneg_left hT2 hβ0
      have hσxl : xl ≤ σ := by rw [hσeq]; linarith
      have hσ2 : xl ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hxl0 hσxl 2
      have hβ32 : 32 ≤ β := by
        have := mul_nonneg hα0 (Nat.cast_nonneg (v p1) : (0:ℝ) ≤ v p1)
        linarith
      have hfin : 1 ≤ 2 * ψ + 2 * ϕ + 4 * xl ^ 2 := fin_ineq ψ ϕ xl hpart
      have e1 : α * (ψ / ((N : ℝ) * v p1) - (v p1 : ℝ) / 2 * ϕ) = 2 * ψ - α * (v p1 : ℝ) / 2 * ϕ := by
        linear_combination hαN
      have e2 : β * (((v p2 : ℝ) - ℓ) * ϕ / 4 + σ ^ 2 / 8) =
          β * ((v p2 : ℝ) - ℓ) / 4 * ϕ + β * σ ^ 2 / 8 := by ring
      rw [e1] at hA; rw [e2] at hB
      have h4 := mul_le_mul_of_nonneg_right hcoef hϕ0
      have h5 := mul_le_mul_of_nonneg_left hσ2 hβ0
      have h6 : 32 * xl ^ 2 ≤ β * xl ^ 2 := mul_le_mul_of_nonneg_right hβ32 (sq_nonneg _)
      linarith
  · -- buyer 1 bids above `ℓ`
    rw [if_neg (by omega), if_neg (by omega)]
    have hd : ∀ b, dev1 v p1 ℓ (Function.update a p2 b) = 0 := fun b => by
      unfold dev1; rw [if_neg (by rw [hupd1]; omega)]
    have hT1 : T1 = 0 := sum_eq_zero fun b _ => by rw [hd b, mul_zero]
    have hKs : Ks = 0 := sum_eq_zero fun b _ => by
      split_ifs with h
      · rw [fpa_lose v p2 _ ⟨p1, by rw [hupd1, hupd2]; omega⟩, mul_zero]
      · rfl
    rw [hT1, hKs]
    have := mul_nonneg hβ0 (mul_nonneg hσ0 hQ0)
    simp only [mul_zero, sub_zero, zero_add]
    exact this

end Core

end C52

namespace D5

open FPA SM C52

variable {N : ℕ} (v : Fin N → ℕ)

/-- Deviation value of equation (10) for `hᵀ` of player `i`. -/
noncomputable def devS (i : Fin N) (T : Finset (Fin (v i))) (a : ∀ j, Fin (v j)) : ℝ :=
  if a i ∈ T then
    (∑ b' ∈ univ \ T, fpaUtil v i (Function.update a i b')) / ((univ \ T).card : ℝ) - fpaUtil v i a
  else 0

lemma devS_ge (i : Fin N) (T : Finset (Fin (v i))) (a : ∀ j, Fin (v j)) : -(v i : ℝ) ≤ devS v i T a := by
  unfold devS
  have hv : (0:ℝ) ≤ v i := Nat.cast_nonneg _
  split_ifs
  · have h1 : 0 ≤ (∑ b' ∈ univ \ T, fpaUtil v i (Function.update a i b')) / ((univ \ T).card : ℝ) :=
      div_nonneg (sum_nonneg fun _ _ => fpa_nonneg v i _) (Nat.cast_nonneg _)
    have h2 := fpa_le v i a
    have h3 : (0:ℝ) ≤ ((a i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · linarith

lemma devS_single (i : Fin N) (T : Finset (Fin (v i))) (e : Fin (v i)) (hT : univ \ T = {e})
    (a : ∀ j, Fin (v j)) :
    devS v i T a = if a i ∈ T then fpaUtil v i (Function.update a i e) - fpaUtil v i a else 0 := by
  unfold devS; rw [hT, sum_singleton, card_singleton, Nat.cast_one, div_one]

lemma devS_nonneg_of_zero (i : Fin N) (T : Finset (Fin (v i))) (a : ∀ j, Fin (v j))
    (h : a i ∈ T → fpaUtil v i a = 0) : 0 ≤ devS v i T a := by
  unfold devS
  split_ifs with hi
  · rw [h hi, sub_zero]
    exact div_nonneg (sum_nonneg fun _ _ => fpa_nonneg v i _) (Nat.cast_nonneg _)
  · exact le_rfl

section CaseI

variable (p1 p2 : Fin N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2)

/-- Buyer 1 deviates from every bid `≠ v₂` to `v₂`. -/
def T1I (hv : v p2 < v p1) : Finset (Fin (v p1)) := univ.filter (fun b => b.val ≠ v p2)

/-- Buyer 2 deviates from every bid `≠ v₂ - 1` to `v₂ - 1`. -/
def T2I : Finset (Fin (v p2)) := univ.filter (fun b => b.val + 1 ≠ v p2)

include h12 hoth in
/-- Case (I) of Appendix D.5, pure profiles (also the second step of Case (II)). -/
lemma caseI (hN : 2 ≤ N) (hv2 : 1 ≤ v p2) (hv : v p2 + 2 ≤ v p1) (a : ∀ j, Fin (v j))
    (hb : v p2 ≤ (a p1).val + 1 ∨ (v p2 + 3 ≤ v p1 ∧ v p2 ≤ (a p1).val + 2)) :
    (if (a p1).val ≠ v p2 then (1:ℝ) else 0) ≤
      2 * devS v p1 (T1I v p1 p2 (by omega)) a + 3 * N * devS v p2 (T2I v p2) a := by
  set e1 : Fin (v p1) := ⟨v p2, by omega⟩ with he1
  set e2 : Fin (v p2) := ⟨v p2 - 1, by omega⟩ with he2
  have hc1 : univ \ T1I v p1 p2 (by omega) = {e1} := by
    ext b; simp only [T1I, mem_sdiff, mem_univ, mem_filter, true_and, not_not, mem_singleton, e1,
      Fin.ext_iff]
  have hc2 : univ \ T2I v p2 = {e2} := by
    ext b; simp only [T2I, mem_sdiff, mem_univ, mem_filter, true_and, not_not, mem_singleton, e2,
      Fin.ext_iff]; omega
  rw [devS_single v p1 _ e1 hc1, devS_single v p2 _ e2 hc2]
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hol := others_lt v p1 p2 hoth a
  have hv1r : ((v p2 : ℕ) : ℝ) + 2 ≤ v p1 := by exact_mod_cast hv
  -- buyer 1's deviation to `v₂` wins outright
  have hu1e : fpaUtil v p1 (Function.update a p1 e1) = (v p1 : ℝ) - v p2 := by
    rw [fpa_sole v p1 _ (fun j hj => by
      rw [Function.update_self, Function.update_of_ne hj]; have := hol j hj; simp only [e1]; omega),
      Function.update_self]
  -- buyer 2's deviation is harmless when buyer 2 loses
  have hdev2 : (fpaUtil v p2 a = 0 ∨ (a p2).val + 1 = v p2) →
      0 ≤ (if a p2 ∈ T2I v p2 then fpaUtil v p2 (Function.update a p2 e2) - fpaUtil v p2 a else 0) := by
    intro h
    split_ifs with hi
    · rcases h with h | h
      · rw [h, sub_zero]; exact fpa_nonneg v p2 _
      · simp [T2I] at hi; omega
    · exact le_rfl
  by_cases h1 : (a p1).val = v p2
  · -- `b₁ = v₂`: nothing to show
    rw [if_neg (not_not.2 h1), if_neg (by simp [T1I, h1])]
    have := hdev2 (Or.inl (fpa_lose v p2 a ⟨p1, by have := (a p2).2; omega⟩))
    nlinarith
  rw [if_pos h1, if_pos (by simp [T1I, h1]), hu1e]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · -- `b₁ < v₂`
    by_cases hlo : (a p1).val + 1 = v p2
    · -- `b₁ = v₂ - 1`
      by_cases htie : ∃ j, j ≠ p1 ∧ (a j : ℕ) = a p1
      · have hmax : ∀ j, (a j : ℕ) ≤ a p1 := fun j => by
          by_cases hj : j = p1
          · rw [hj]
          · have := hol j hj; omega
        have hu1 := fpa_tie v p1 a hmax htie
        have hb1 : ((a p1 : ℕ) : ℝ) = (v p2 : ℝ) - 1 := by
          have : (a p1 : ℕ) + 1 = v p2 := hlo
          have : ((a p1 : ℕ) : ℝ) + 1 = v p2 := by exact_mod_cast this
          linarith
        rw [hb1] at hu1
        have := hdev2 (by
          by_cases h2 : (a p2).val + 1 = v p2
          · exact Or.inr h2
          · left; exact fpa_lose v p2 a ⟨p1, by have := (a p2).2; omega⟩)
        have hN0 : (0:ℝ) ≤ 3 * N := by positivity
        nlinarith [mul_nonneg hN0 this]
      · push Not at htie
        have hsole : ∀ j, j ≠ p1 → (a j : ℕ) < a p1 := fun j hj => by
          have := hol j hj; have := htie j hj; omega
        rw [fpa_sole v p1 a hsole]
        have hb1 : ((a p1 : ℕ) : ℝ) = (v p2 : ℝ) - 1 := by
          have : ((a p1 : ℕ) : ℝ) + 1 = v p2 := by exact_mod_cast hlo
          linarith
        have hp2 : a p2 ∈ T2I v p2 := by
          simp only [T2I, mem_filter, mem_univ, true_and]; have := hsole p2 h12.symm; omega
        rw [if_pos hp2, fpa_lose v p2 a ⟨p1, hsole p2 h12.symm⟩, sub_zero]
        have hmax : ∀ j, ((Function.update a p2 e2) j : ℕ) ≤ (Function.update a p2 e2) p2 := by
          intro j
          rw [Function.update_self]
          by_cases hj : j = p2
          · rw [hj, Function.update_self]
          · rw [Function.update_of_ne hj]; simp only [e2]
            by_cases hj1 : j = p1
            · rw [hj1]; omega
            · have := hol j hj1; omega
        have hu2 := fpa_max v p2 _ hmax
        rw [Function.update_self] at hu2
        have e2v : (((e2 : Fin (v p2)) : ℕ) : ℝ) = (v p2 : ℝ) - 1 := by
          simp only [e2]; rw [Nat.cast_sub hv2]; simp
        rw [e2v] at hu2
        have : (1:ℝ) / N ≤ fpaUtil v p2 (Function.update a p2 e2) := by
          convert hu2 using 2; ring
        have hNpos : (0:ℝ) < N := by linarith
        have h3 : 3 * N * (1 / (N : ℝ)) = 3 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 3 * N)]
    · -- `b₁ = v₂ - 2` and `v₁ ≥ v₂ + 3`
      have hb2 : (a p1).val + 2 = v p2 := by omega
      have hv3 : v p2 + 3 ≤ v p1 := by omega
      have hv3r : ((v p2 : ℕ) : ℝ) + 3 ≤ v p1 := by exact_mod_cast hv3
      have hb1 : ((a p1 : ℕ) : ℝ) = (v p2 : ℝ) - 2 := by
        have : ((a p1 : ℕ) : ℝ) + 2 = v p2 := by exact_mod_cast hb2
        linarith
      by_cases hout : ∃ j, (a p1 : ℕ) < a j
      · rw [fpa_lose v p1 a hout, sub_zero]
        obtain ⟨j, hj⟩ := hout
        have := hdev2 (by
          by_cases h2 : (a p2).val + 1 = v p2
          · exact Or.inr h2
          · left
            refine fpa_lose v p2 a ⟨j, ?_⟩
            have hj1 : j ≠ p1 := fun h => by rw [h] at hj; omega
            have := hol j hj1
            by_cases hj2 : j = p2
            · rw [hj2] at hj; omega
            · have := (a p2).2; have := hol p2 h12.symm; omega)
        have hN0 : (0:ℝ) ≤ 3 * N := by positivity
        nlinarith [mul_nonneg hN0 this]
      · push Not at hout
        -- buyer 2's deviation to `v₂ - 1` wins outright
        have hu2e : fpaUtil v p2 (Function.update a p2 e2) = 1 := by
          rw [fpa_sole v p2 _ (fun j hj => by
            rw [Function.update_self, Function.update_of_ne hj]
            have := hout j; simp only [e2]; omega), Function.update_self]
          simp only [e2]; rw [Nat.cast_sub hv2]; simp
        have hp2 : a p2 ∈ T2I v p2 := by
          simp only [T2I, mem_filter, mem_univ, true_and]; have := hout p2; omega
        rw [if_pos hp2, hu2e]
        by_cases htie : ∃ j, j ≠ p1 ∧ (a j : ℕ) = a p1
        · have hu1 := fpa_tie v p1 a hout htie
          rw [hb1] at hu1
          have hu2 : fpaUtil v p2 a ≤ 1 := by
            by_cases h2 : (a p2 : ℕ) = a p1
            · have := fpa_tie v p2 a (fun j => by have := hout j; omega) ⟨p1, h12, by omega⟩
              have e : ((a p2 : ℕ) : ℝ) = (v p2 : ℝ) - 2 := by rw [← hb1]; exact_mod_cast h2
              rw [e] at this; linarith
            · rw [fpa_lose v p2 a ⟨p1, by have := hout p2; omega⟩]; norm_num
          have hN0 : (0:ℝ) ≤ 3 * N := by positivity
          nlinarith [mul_nonneg hN0 (by linarith : (0:ℝ) ≤ 1 - fpaUtil v p2 a)]
        · push Not at htie
          have hsole : ∀ j, j ≠ p1 → (a j : ℕ) < a p1 := fun j hj => by
            have := hout j; have := htie j hj; omega
          rw [fpa_sole v p1 a hsole, fpa_lose v p2 a ⟨p1, hsole p2 h12.symm⟩, hb1]
          nlinarith
  · -- `b₁ > v₂`
    have hsole : ∀ j, j ≠ p1 → (a j : ℕ) < a p1 := fun j hj => by have := hol j hj; omega
    rw [fpa_sole v p1 a hsole]
    have hb1 : (v p2 : ℝ) + 1 ≤ ((a p1 : ℕ) : ℝ) := by exact_mod_cast hgt
    have := hdev2 (Or.inl (fpa_lose v p2 a ⟨p1, hsole p2 h12.symm⟩))
    have hN0 : (0:ℝ) ≤ 3 * N := by positivity
    nlinarith [mul_nonneg hN0 this]

end CaseI

section CaseII

variable (p1 p2 : Fin N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2)

/-- Case (II), first step: buyer 1 deviates from every bid `∉ {v₂ - 1, v₂}` to the uniform
distribution on `{v₂ - 1, v₂}`. -/
def T1A : Finset (Fin (v p1)) := univ.filter (fun b => b.val + 1 ≠ v p2 ∧ b.val ≠ v p2)

include h12 hoth in
lemma caseIIA (hN : 2 ≤ N) (hv2 : 1 ≤ v p2) (hv : v p1 = v p2 + 2) (a : ∀ j, Fin (v j))
    (hb : v p2 ≤ (a p1).val + 2) :
    (if (a p1).val + 2 = v p2 ∨ (a p1).val = v p2 + 1 then (1:ℝ) else 0) ≤
      2 * N * devS v p1 (T1A v p1 p2) a + (3 * N + 1) * devS v p2 (T2I v p2) a := by
  set f1 : Fin (v p1) := ⟨v p2 - 1, by omega⟩ with hf1
  set f2 : Fin (v p1) := ⟨v p2, by omega⟩ with hf2
  set e2 : Fin (v p2) := ⟨v p2 - 1, by omega⟩ with he2
  have hf12 : f1 ≠ f2 := by simp only [f1, f2, ne_eq, Fin.ext_iff]; omega
  have hc1 : univ \ T1A v p1 p2 = {f1, f2} := by
    ext b; simp only [T1A, mem_sdiff, mem_univ, mem_filter, true_and, not_and_or, not_not,
      mem_insert, mem_singleton, f1, f2, Fin.ext_iff]; omega
  have hc2 : univ \ T2I v p2 = {e2} := by
    ext b; simp only [T2I, mem_sdiff, mem_univ, mem_filter, true_and, not_not, mem_singleton, e2,
      Fin.ext_iff]; omega
  have hdS1 : devS v p1 (T1A v p1 p2) a = if a p1 ∈ T1A v p1 p2 then
      (fpaUtil v p1 (Function.update a p1 f1) + fpaUtil v p1 (Function.update a p1 f2)) / 2 -
        fpaUtil v p1 a else 0 := by
    unfold devS; rw [hc1, sum_pair hf12, card_pair hf12]; norm_num
  rw [hdS1, devS_single v p2 _ e2 hc2]
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hol := others_lt v p1 p2 hoth a
  have hvr : (v p1 : ℝ) = v p2 + 2 := by exact_mod_cast hv
  have hu1f2 : fpaUtil v p1 (Function.update a p1 f2) = 2 := by
    rw [fpa_sole v p1 _ (fun j hj => by
      rw [Function.update_self, Function.update_of_ne hj]; have := hol j hj; simp only [f2]; omega),
      Function.update_self]
    simp only [f2]; rw [hvr]; ring
  have hu1f1 : (3:ℝ) / N ≤ fpaUtil v p1 (Function.update a p1 f1) := by
    have := fpa_max v p1 (Function.update a p1 f1) (fun j => by
      rw [Function.update_self]
      by_cases hj : j = p1
      · rw [hj, Function.update_self]
      · rw [Function.update_of_ne hj]; have := hol j hj; simp only [f1]; omega)
    rw [Function.update_self] at this
    refine le_trans (le_of_eq ?_) this
    simp only [f1]; rw [Nat.cast_sub hv2, hvr]; push_cast; ring
  have hdev2 : (fpaUtil v p2 a = 0 ∨ (a p2).val + 1 = v p2) →
      0 ≤ (if a p2 ∈ T2I v p2 then fpaUtil v p2 (Function.update a p2 e2) - fpaUtil v p2 a else 0) := by
    intro h
    split_ifs with hi
    · rcases h with h | h
      · rw [h, sub_zero]; exact fpa_nonneg v p2 _
      · simp [T2I] at hi; omega
    · exact le_rfl
  have hN0 : (0:ℝ) ≤ 3 * N + 1 := by positivity
  have hN1 : (0:ℝ) ≤ 2 * N := by positivity
  by_cases hmid : (a p1).val + 1 = v p2 ∨ (a p1).val = v p2
  · -- `b₁ ∈ {v₂ - 1, v₂}`: no gain, no loss
    rw [if_neg (by omega), if_neg (by simp only [T1A, mem_filter, mem_univ, true_and]; omega)]
    have := hdev2 (by
      by_cases h2 : (a p2).val + 1 = v p2
      · exact Or.inr h2
      · left; exact fpa_lose v p2 a ⟨p1, by have := (a p2).2; omega⟩)
    nlinarith [mul_nonneg hN0 this]
  have hin : a p1 ∈ T1A v p1 p2 := by simp only [T1A, mem_filter, mem_univ, true_and]; omega
  rw [if_pos (by omega), if_pos hin, hu1f2]
  by_cases htop : (a p1).val = v p2 + 1
  · -- `b₁ = v₁ - 1`: wins outright with utility 1
    have hsole : ∀ j, j ≠ p1 → (a j : ℕ) < a p1 := fun j hj => by have := hol j hj; omega
    rw [fpa_sole v p1 a hsole]
    have hb : ((a p1 : ℕ) : ℝ) = (v p2 : ℝ) + 1 := by exact_mod_cast htop
    rw [hb, hvr]
    have := hdev2 (Or.inl (fpa_lose v p2 a ⟨p1, hsole p2 h12.symm⟩))
    have h3 : 2 * N * (3 / (N : ℝ)) = 6 := by field_simp; ring
    have h4 := mul_le_mul_of_nonneg_left hu1f1 hN1
    nlinarith [mul_nonneg hN0 this]
  · -- `b₁ = v₂ - 2`
    have hb2 : (a p1).val + 2 = v p2 := by omega
    have hb1 : ((a p1 : ℕ) : ℝ) = (v p2 : ℝ) - 2 := by
      have : ((a p1 : ℕ) : ℝ) + 2 = v p2 := by exact_mod_cast hb2
      linarith
    by_cases hout : ∃ j, (a p1 : ℕ) < a j
    · rw [fpa_lose v p1 a hout, sub_zero]
      obtain ⟨j, hj⟩ := hout
      have := hdev2 (by
        by_cases h2 : (a p2).val + 1 = v p2
        · exact Or.inr h2
        · left
          refine fpa_lose v p2 a ⟨j, ?_⟩
          have hj1 : j ≠ p1 := fun h => by rw [h] at hj; omega
          have := hol j hj1
          by_cases hj2 : j = p2
          · rw [hj2] at hj; omega
          · have := (a p2).2; have := hol p2 h12.symm; omega)
      have h0 := fpa_nonneg v p1 (Function.update a p1 f1)
      nlinarith [mul_nonneg hN0 this]
    · push Not at hout
      have hu1f1' : fpaUtil v p1 (Function.update a p1 f1) = 3 := by
        rw [fpa_sole v p1 _ (fun j hj => by
          rw [Function.update_self, Function.update_of_ne hj]; have := hout j; simp only [f1]; omega),
          Function.update_self]
        simp only [f1]; rw [Nat.cast_sub hv2, hvr]; push_cast; ring
      rw [hu1f1']
      have hu2e : fpaUtil v p2 (Function.update a p2 e2) = 1 := by
        rw [fpa_sole v p2 _ (fun j hj => by
          rw [Function.update_self, Function.update_of_ne hj]
          have := hout j; simp only [e2]; omega), Function.update_self]
        simp only [e2]; rw [Nat.cast_sub hv2]; simp
      have hp2 : a p2 ∈ T2I v p2 := by
        simp only [T2I, mem_filter, mem_univ, true_and]; have := hout p2; omega
      rw [if_pos hp2, hu2e]
      by_cases htie : ∃ j, j ≠ p1 ∧ (a j : ℕ) = a p1
      · have hu1 := fpa_tie v p1 a hout htie
        rw [hb1, hvr] at hu1
        have hu2 : fpaUtil v p2 a ≤ 1 := by
          by_cases h2 : (a p2 : ℕ) = a p1
          · have := fpa_tie v p2 a (fun j => by have := hout j; omega) ⟨p1, h12, by omega⟩
            have e : ((a p2 : ℕ) : ℝ) = (v p2 : ℝ) - 2 := by rw [← hb1]; exact_mod_cast h2
            rw [e] at this; linarith
          · rw [fpa_lose v p2 a ⟨p1, by have := hout p2; omega⟩]; norm_num
        nlinarith [mul_nonneg hN0 (by linarith : (0:ℝ) ≤ 1 - fpaUtil v p2 a)]
      · push Not at htie
        have hsole : ∀ j, j ≠ p1 → (a j : ℕ) < a p1 := fun j hj => by
          have := hout j; have := htie j hj; omega
        rw [fpa_sole v p1 a hsole, fpa_lose v p2 a ⟨p1, hsole p2 h12.symm⟩, hb1, hvr]
        nlinarith

end CaseII

end D5

namespace GLU

open FPA SM RT C52 D5

lemma T32geom (lam : ℝ) (K : ℕ) : ∀ k m : ℕ, m + 1 + k = K →
    ∑ l ∈ Ico (m + 1) K, lam * (1 + lam) ^ (K - 1 - l) = (1 + lam) ^ k - 1 := by
  intro k
  induction k with
  | zero => intro m hm; subst hm; simp
  | succ k ih =>
    intro m hm
    rw [sum_eq_sum_Ico_succ_bot (by omega), ih (m + 1) (by omega)]
    have : K - 1 - (m + 1) = k := by omega
    rw [this, pow_succ]; ring

lemma sum_prod_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → Type*} [∀ i, Fintype (B i)]
    (F : Profile B) : ∑ a : (∀ j, B j), ∏ j, F j (a j) = ∏ j, ∑ b, F j b := by
  rw [Finset.prod_univ_sum]; simp

lemma marg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (x : Profile A) (hx : x ∈ mixedProfiles A) (i : ι) (g : A i → ℝ) :
    ∑ a : (∀ j, A j), (∏ j, x j (a j)) * g (a i) = ∑ b, x i b * g b := by
  set F : Profile A := Function.update x i (fun b => x i b * g b)
  have hF : ∀ a : (∀ j, A j), (∏ j, x j (a j)) * g (a i) = ∏ j, F j (a j) := by
    intro a
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => F j (a j)) (mem_univ i)]
    have : ∏ j ∈ univ.erase i, F j (a j) = ∏ j ∈ univ.erase i, x j (a j) :=
      prod_congr rfl fun j hj => by simp only [F]; rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [this]; simp only [F, Function.update_self]; ring
  simp only [hF]
  rw [sum_prod_eq, Fintype.prod_eq_single i]
  · simp [F]
  · intro j hj; simp only [F]; rw [Function.update_of_ne hj]; exact (hx j).2

lemma vgrad_mul {α : Type*} [Fintype α] [DecidableEq α] (f : (α → ℝ) → ℝ) (c : ℝ) (y : α → ℝ)
    (hf : DifferentiableAt ℝ f y) : vgrad (fun z => c * f z) y = c • vgrad f y := by
  funext a
  simp only [vgrad, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul hf]; rfl

lemma dotp_smul {α : Type*} [Fintype α] (c : ℝ) (v w : α → ℝ) : dotp (c • v) w = c * dotp v w := by
  simp [dotp, mul_sum, mul_assoc]

section Levels

variable {N : ℕ} (v : Fin N → ℕ) (p1 p2 : Fin N)

/-- The rate of `hᵀ` for player `i` in the auction, as a multilinear sum of `devS`. -/
lemma rate_devS (i : Fin N) (T : Finset (Fin (v i))) (x : Profile (fun i => Fin (v i)))
    (hx : x ∈ mixedProfiles (fun i => Fin (v i))) :
    dotp (vgrad (hS T) (x i)) (utilGrad (fpaUtil v) i x) =
      ∑ a : (∀ j, Fin (v j)), (∏ j, x j (a j)) * devS v i T a := by
  rw [rate_hS (fpaUtil v) i T x hx]; rfl

/-- From pure profiles to mixed profiles, for multilinear integrands depending on buyer 1's
bid on the right. -/
lemma lift_pure (x : Profile (fun i => Fin (v i))) (hx : x ∈ mixedProfiles (fun i => Fin (v i)))
    (Φ : (∀ j, Fin (v j)) → ℝ) (Ψ : Fin (v p1) → ℝ) (h : ∀ a, Ψ (a p1) ≤ Φ a) :
    ∑ b, x p1 b * Ψ b ≤ ∑ a : (∀ j, Fin (v j)), (∏ j, x j (a j)) * Φ a := by
  rw [← marg x hx p1 Ψ]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a)
    (prod_nonneg fun j _ => (hx j).1 _)

lemma lev52 (hN : 2 ≤ N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2)
    (hv21 : v p2 ≤ v p1) (ℓ : ℕ) (hl : ℓ + 2 < v p2) (c : Fin (v p2) → ℝ)
    (hc : ∀ b : Fin (v p2), c b = if b.val ≤ ℓ then 0 else if b.val = ℓ + 1 then 1 / 2
      else -1 / (2 * ((v p2 : ℝ) - ℓ - 2)))
    (α β C : ℝ) (hα : α = 2 * N * v p1) (hβ : β = 2 * α * v p1 + 32)
    (hC : C = α * v p1 + 2 * β * v p1)
    (x : Profile (fun i => Fin (v i))) (hx : x ∈ mixedProfiles (fun i => Fin (v i))) :
    ∑ b, x p1 b * ((if b.val = ℓ then 1 else 0) - C * (if b.val < ℓ then 1 else 0)) ≤
      α * dotp (vgrad (hS (univ.filter (fun b : Fin (v p1) => b.val ≤ ℓ))) (x p1))
          (utilGrad (fpaUtil v) p1 x) +
        β * dotp (vgrad (gS (univ.filter (fun b : Fin (v p2) => b.val ≤ ℓ)) c) (x p2))
          (utilGrad (fpaUtil v) p2 x) := by
  set L1 := univ.filter (fun b : Fin (v p1) => b.val ≤ ℓ) with hL1
  set L2 := univ.filter (fun b : Fin (v p2) => b.val ≤ ℓ) with hL2
  set σ := ∑ b ∈ L2, x p2 b with hσdef
  set K := 1 - ∑ b, c b * x p2 b with hKdef
  set k : Fin (v p2) → ℝ := fun b' => K / ((v p2 : ℝ) - ℓ - 1) - c b' * hS L2 (x p2) / σ with hkdef
  have h1 : dotp (vgrad (hS L1) (x p1)) (utilGrad (fpaUtil v) p1 x) =
      ∑ a : (∀ j, Fin (v j)), (∏ j, x j (a j)) * dev1 v p1 ℓ a := by
    rw [rate_hS (fpaUtil v) p1 L1 x hx]
    refine sum_congr rfl fun a _ => ?_
    unfold dev1
    rw [hL1, card_compl_le _ _ (by omega)]
    simp only [mem_filter, mem_univ, true_and]
  have h2 : dotp (vgrad (gS L2 c) (x p2)) (utilGrad (fpaUtil v) p2 x) =
      ∑ a : (∀ j, Fin (v j)), (∏ j, x j (a j)) * dev2 v p2 ℓ K k a := by
    have hsub : L2 ⊂ univ := by
      refine ssubset_univ_iff.2 fun h => ?_
      have : (⟨v p2 - 1, by omega⟩ : Fin (v p2)) ∈ L2 := h ▸ mem_univ _
      simp only [hL2, mem_filter, mem_univ, true_and] at this; omega
    have hc0 : ∀ a ∈ L2, c a = 0 := fun a ha => by
      rw [hc a, if_pos (by simpa [hL2] using ha)]
    have hσ0 : 0 ≤ σ := sum_nonneg fun b _ => (hx p2).1 b
    rcases hσ0.eq_or_lt with h0 | hpos
    · -- degenerate case: buyer 2 never bids `≤ ℓ`
      have hz : ∀ b ∈ L2, x p2 b = 0 := fun b hb =>
        (sum_eq_zero_iff_of_nonneg (fun b _ => (hx p2).1 b)).1 h0.symm b hb
      have hcompl : 1 - ∑ b ∈ univ \ L2, x p2 b = 0 := by
        have := sum_sdiff (subset_univ L2) (f := x p2); rw [(hx p2).2] at this
        rw [← hσdef] at this; linarith
      have hH : hS L2 (x p2) = 0 := by
        rw [hS_val L2 (x p2) (hx p2), ← hσdef, ← h0, sum_eq_zero fun b hb => by rw [hz b hb]; ring]
        ring
      have hv0 : vgrad (gS L2 c) (x p2) = 0 := by
        funext a
        rw [(vgrad_gS L2 c (x p2)).2 a, hcompl, hH]
        split_ifs with ha
        · rw [hz a ha]; simp
        · simp
      rw [hv0]
      simp only [dotp, Pi.zero_apply, zero_mul, sum_const_zero]
      symm
      refine sum_eq_zero fun a _ => ?_
      unfold dev2
      split_ifs with ha
      · rw [prod_eq_zero (mem_univ p2) (hz _ (by simpa [hL2] using ha)), zero_mul]
      · rw [mul_zero]
    · rw [lemma_4_2 (fpaUtil v) p2 L2 hsub c hc0 x hx hpos, sum_filter]
      refine sum_congr rfl fun a _ => ?_
      unfold dev2
      have hcard : ((univ \ L2).card : ℝ) = (v p2 : ℝ) - ℓ - 1 := card_compl_le _ _ (by omega)
      by_cases ha : a p2 ∈ L2
      · have ha' : (a p2).val ≤ ℓ := by simpa [hL2] using ha
        rw [if_pos ha, if_pos ha', hcard]
      · have ha' : ¬ (a p2).val ≤ ℓ := by simpa [hL2] using ha
        rw [if_neg ha, if_neg ha', mul_zero]
  rw [h1, h2, mul_sum, mul_sum, ← sum_add_distrib]
  have hcomb : ∀ a : (∀ j, Fin (v j)), α * ((∏ j, x j (a j)) * dev1 v p1 ℓ a) +
      β * ((∏ j, x j (a j)) * dev2 v p2 ℓ K k a) =
      (∏ j, x j (a j)) * (α * dev1 v p1 ℓ a + β * dev2 v p2 ℓ K k a) := fun a => by ring
  simp only [hcomb]
  set b0 : Fin (v p2) := ⟨0, by omega⟩
  rw [expand x p2 b0, ← marg x hx p1, expand x p2 b0]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun j _ => (hx j).1 _)
  have hcore := core52 v p1 p2 hN h12 hoth hv21 ℓ hl (x p2) (hx p2) c hc α β C hα hβ hC a
  refine le_trans (le_of_eq ?_) hcore
  simp only [Function.update_of_ne h12]
  rw [← sum_mul, (hx p2).2, one_mul]

lemma levS (T1 : Finset (Fin (v p1))) (T2 : Finset (Fin (v p2))) (α β : ℝ) (Ψ : Fin (v p1) → ℝ)
    (h : ∀ a, Ψ (a p1) ≤ α * devS v p1 T1 a + β * devS v p2 T2 a)
    (x : Profile (fun i => Fin (v i))) (hx : x ∈ mixedProfiles (fun i => Fin (v i))) :
    ∑ b, x p1 b * Ψ b ≤
      α * dotp (vgrad (hS T1) (x p1)) (utilGrad (fpaUtil v) p1 x) +
        β * dotp (vgrad (hS T2) (x p2)) (utilGrad (fpaUtil v) p2 x) := by
  rw [rate_devS v p1 T1 x hx, rate_devS v p2 T2 x hx, mul_sum, mul_sum, ← sum_add_distrib]
  have : ∀ a : (∀ j, Fin (v j)), α * ((∏ j, x j (a j)) * devS v p1 T1 a) +
      β * ((∏ j, x j (a j)) * devS v p2 T2 a) =
      (∏ j, x j (a j)) * (α * devS v p1 T1 a + β * devS v p2 T2 a) := fun a => by ring
  simp only [this]
  exact lift_pure v p1 x hx _ Ψ h

end Levels

/-! ### Combining the levels -/

lemma comb_outcome (K : ℕ) (m : ℕ) (C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l) :
    (if m < K then (1:ℝ) else 0) ≤
      ∑ l ∈ range K, (1 + ∑ l' ∈ range K, C l') ^ (K - 1 - l) *
        ((if m = l then 1 else 0) - C l * (if m < l then 1 else 0)) := by
  set lam := ∑ l' ∈ range K, C l' with hlam
  have hlam0 : 0 ≤ lam := sum_nonneg fun l _ => hC l
  have hCl : ∀ l < K, C l ≤ lam := fun l hl =>
    single_le_sum (f := C) (fun l _ => hC l) (mem_range.2 hl)
  have hε : ∀ l, 0 < (1 + lam) ^ (K - 1 - l) := fun l => pow_pos (by linarith) _
  split_ifs with hm
  · rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le m) hm.le,
      sum_eq_sum_Ico_succ_bot hm, if_pos rfl, if_neg (lt_irrefl m)]
    have hlow : 0 ≤ ∑ l ∈ Ico 0 m, (1 + lam) ^ (K - 1 - l) *
        ((if m = l then (1:ℝ) else 0) - C l * (if m < l then 1 else 0)) := by
      refine sum_nonneg fun l hl => ?_
      have := (mem_Ico.1 hl).2
      rw [if_neg (by omega), if_neg (by omega)]; simp
    have hhigh : ∑ l ∈ Ico (m + 1) K, -(lam * (1 + lam) ^ (K - 1 - l)) ≤
        ∑ l ∈ Ico (m + 1) K, (1 + lam) ^ (K - 1 - l) *
          ((if m = l then (1:ℝ) else 0) - C l * (if m < l then 1 else 0)) := by
      refine sum_le_sum fun l hl => ?_
      have := (mem_Ico.1 hl)
      rw [if_neg (by omega), if_pos (by omega)]
      have h1 := hCl l (by omega)
      have h3 := (hε l).le
      nlinarith
    rw [sum_neg_distrib, T32geom lam K (K - 1 - m) m (by omega)] at hhigh
    have : (1 + lam) ^ (K - 1 - m) * (1 - C m * 0) = (1 + lam) ^ (K - 1 - m) := by ring
    linarith
  · push Not at hm
    refine sum_nonneg fun l hl => ?_
    have := mem_range.1 hl
    rw [if_neg (by omega), if_neg (by omega)]; simp

/-- **Combination of the levels (Theorem 3.2, Part 1, for buyer 1's eliminations).** -/
lemma combine {β : Type*} [Fintype β] (K : ℕ) (lev : β → ℕ) (C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l)
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (R : ℕ → ℝ)
    (h : ∀ l < K, ∑ b, w b * ((if lev b = l then 1 else 0) - C l * (if lev b < l then 1 else 0)) ≤ R l) :
    ∑ b, w b * (if lev b < K then 1 else 0) ≤
      ∑ l ∈ range K, (1 + ∑ l' ∈ range K, C l') ^ (K - 1 - l) * R l := by
  set lam := ∑ l' ∈ range K, C l'
  have hε : ∀ l, 0 ≤ (1 + lam) ^ (K - 1 - l) := fun l =>
    (pow_pos (by linarith [sum_nonneg fun l (_ : l ∈ range K) => hC l]) _).le
  calc ∑ b, w b * (if lev b < K then 1 else 0)
      ≤ ∑ b, w b * ∑ l ∈ range K, (1 + lam) ^ (K - 1 - l) *
          ((if lev b = l then 1 else 0) - C l * (if lev b < l then 1 else 0)) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (comb_outcome K (lev b) C hC) (hw b)
    _ = ∑ l ∈ range K, (1 + lam) ^ (K - 1 - l) *
          ∑ b, w b * ((if lev b = l then 1 else 0) - C l * (if lev b < l then 1 else 0)) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun b _ => by ring
    _ ≤ _ := sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (h l (mem_range.1 hl)) (hε l)

end GLU

namespace REG

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def E (w : α → ℝ) : EuclideanSpace ℝ α := WithLp.toLp 2 w

lemma l2_eq (w : α → ℝ) : l2 w = ‖E w‖ := by
  rw [EuclideanSpace.norm_eq, l2]; simp [E]

lemma l2_nonneg (w : α → ℝ) : 0 ≤ l2 w := Real.sqrt_nonneg _

lemma l2_add_le (w z : α → ℝ) : l2 (w + z) ≤ l2 w + l2 z := by
  rw [l2_eq, l2_eq, l2_eq]; exact norm_add_le _ _

lemma l2_smul (c : ℝ) (w : α → ℝ) : l2 (c • w) = |c| * l2 w := by
  rw [l2_eq, l2_eq, show E (c • w) = c • E w from rfl, norm_smul, Real.norm_eq_abs]

lemma l2_sum_le (s : Finset ℕ) (f : ℕ → α → ℝ) : l2 (∑ l ∈ s, f l) ≤ ∑ l ∈ s, l2 (f l) := by
  induction s using Finset.induction_on with
  | empty => simp [l2]
  | insert l s hl ih =>
    rw [sum_insert hl, sum_insert hl]
    exact (l2_add_le _ _).trans (add_le_add le_rfl ih)

lemma tc_sum_zero {y w : α → ℝ} (hw : w ∈ tangentCone (stdSimplex ℝ α) y)
    (hy : y ∈ stdSimplex ℝ α) : ∑ a, w a = 0 := by
  have hcont : Continuous (fun w : α → ℝ => ∑ a, w a) := by fun_prop
  refine closure_minimal ?_ (isClosed_eq hcont continuous_const) hw
  rintro _ ⟨y', hy', γ, _, rfl⟩
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_sum,
    sum_sub_distrib, hy'.2, hy.2, sub_self, mul_zero]

lemma tc_nonneg {y w : α → ℝ} (hw : w ∈ tangentCone (stdSimplex ℝ α) y) (a : α) (hya : y a = 0) :
    0 ≤ w a := by
  have hcont : Continuous (fun w : α → ℝ => w a) := by fun_prop
  refine closure_minimal ?_ (isClosed_le continuous_const hcont) hw
  rintro _ ⟨y', hy', γ, hγ, rfl⟩
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hya, sub_zero]
  exact mul_nonneg hγ (hy'.1 a)

lemma vgrad_mul (f : (α → ℝ) → ℝ) (c : ℝ) (y : α → ℝ) (hf : DifferentiableAt ℝ f y) :
    vgrad (fun z => c * f z) y = c • vgrad f y := by
  funext a
  simp only [vgrad, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul hf]; rfl

lemma vgrad_sum (s : Finset ℕ) (f : ℕ → (α → ℝ) → ℝ) (y : α → ℝ)
    (hf : ∀ l ∈ s, DifferentiableAt ℝ (f l) y) :
    vgrad (fun z => ∑ l ∈ s, f l z) y = ∑ l ∈ s, vgrad (f l) y := by
  funext a
  have hd : HasFDerivAt (fun z => ∑ l ∈ s, f l z) (∑ l ∈ s, fderiv ℝ (f l) y) y :=
    HasFDerivAt.fun_sum fun l hl => (hf l hl).hasFDerivAt
  simp only [vgrad, hd.fderiv, Finset.sum_apply]
  simp

lemma differentiable_sum (s : Finset ℕ) (f : ℕ → (α → ℝ) → ℝ) (y : α → ℝ)
    (hf : ∀ l ∈ s, DifferentiableAt ℝ (f l) y) : DifferentiableAt ℝ (fun z => ∑ l ∈ s, f l z) y :=
  (HasFDerivAt.fun_sum fun l hl => (hf l hl).hasFDerivAt).differentiableAt

/-- Regularity is preserved by non-negative multiples. -/
lemma reg_mul (f : (α → ℝ) → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : LipschitzDifferentiableS f ∧ IsTangentialS f) :
    LipschitzDifferentiableS (fun z => c * f z) ∧ IsTangentialS (fun z => c * f z) := by
  obtain ⟨⟨L, hd, hL⟩, ht⟩ := hf
  refine ⟨⟨c * |L|, fun y hy => (hd y hy).const_mul c, fun y hy z hz => ?_⟩, fun y hy => ?_⟩
  · rw [vgrad_mul f c y (hd y hy), vgrad_mul f c z (hd z hz), ← smul_sub, l2_smul, abs_of_nonneg hc,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hL y hy z hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (l2_nonneg _))) hc
  · refine ⟨(hd y hy).const_mul c, ?_⟩
    rw [vgrad_mul f c y (hd y hy)]
    refine (tangentCone_criterion.{_, 0, 0}).1 y _ hy ?_ ?_
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, tc_sum_zero (ht y hy).2 hy, mul_zero]
    · intro a ha; simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hc (tc_nonneg (ht y hy).2 a ha)

/-- Regularity is preserved by finite sums. -/
lemma reg_sum (s : Finset ℕ) (f : ℕ → (α → ℝ) → ℝ)
    (hf : ∀ l ∈ s, LipschitzDifferentiableS (f l) ∧ IsTangentialS (f l)) :
    LipschitzDifferentiableS (fun z => ∑ l ∈ s, f l z) ∧ IsTangentialS (fun z => ∑ l ∈ s, f l z) := by
  have hex : ∀ l, ∃ L : ℝ, l ∈ s → IsLipDiffS (f l) L := fun l => by
    by_cases hl : l ∈ s
    · obtain ⟨L, hL⟩ := (hf l hl).1; exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose L hL using hex
  have hd : ∀ y ∈ stdSimplex ℝ α, ∀ l ∈ s, DifferentiableAt ℝ (f l) y :=
    fun y hy l hl => ((hL l hl).1 y hy)
  refine ⟨⟨∑ l ∈ s, |L l|, fun y hy => differentiable_sum s f y (hd y hy), fun y hy z hz => ?_⟩,
    fun y hy => ⟨differentiable_sum s f y (hd y hy), ?_⟩⟩
  · rw [vgrad_sum s f y (hd y hy), vgrad_sum s f z (hd z hz), ← sum_sub_distrib, sum_mul]
    refine (l2_sum_le s _).trans (sum_le_sum fun l hl => ?_)
    exact ((hL l hl).2 y hy z hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (l2_nonneg _))
  · rw [vgrad_sum s f y (hd y hy)]
    refine (tangentCone_criterion.{_, 0, 0}).1 y _ hy ?_ ?_
    · simp only [Finset.sum_apply]
      rw [sum_comm]
      exact sum_eq_zero fun l hl => tc_sum_zero ((hf l hl).2 y hy).2 hy
    · intro a ha; simp only [Finset.sum_apply]
      exact sum_nonneg fun l hl => tc_nonneg ((hf l hl).2 y hy).2 a ha

/-- Regularity of the cubic potential `g^{S,c}` on the full simplex (Proposition 4.3, `Aˡ = α`). -/
lemma reg_gS (S : Finset α) (hS' : S ⊂ univ) (c : α → ℝ) (hc1 : ∀ a ∈ S, c a = 0)
    (hc2 : ∑ a, c a = 0)
    (hc3 : ∀ a ∉ S, -2 / (((univ \ S).card : ℝ) + 1) ≤ c a ∧ c a ≤ 1) :
    LipschitzDifferentiableS (gS S c) ∧ IsTangentialS (gS S c) := by
  have h := proposition_4_3 S univ hS' (fun b => c b.1) (fun b hb => hc1 b.1 hb)
    (by rw [← hc2]; exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv mem_univ) _ _ (fun _ => rfl))
    (fun b hb => hc3 b.1 hb)
  have e1 : S ∪ (univ \ univ) = S := by simp
  have e2 : padS univ (fun b : {a // a ∈ (univ : Finset α)} => c b.1) = c := by
    funext a; simp [padS]
  rw [e1, e2] at h
  exact ⟨h.2.1, h.2.2.1⟩

lemma gS_zero (S : Finset α) : gS S 0 = hS S := by funext z; simp [gS]

lemma reg_hS (S : Finset α) (hS' : S ⊂ univ) :
    LipschitzDifferentiableS (hS S) ∧ IsTangentialS (hS S) := by
  have := reg_gS S hS' 0 (fun _ _ => rfl) (by simp) (fun a _ => ⟨by
    have : (0:ℝ) ≤ ((univ \ S).card : ℝ) + 1 := by positivity
    simp only [Pi.zero_apply]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this, by simp⟩)
  rwa [gS_zero] at this

end REG

namespace RG

open REG

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma pgrad_unit (g : (α → ℝ) → ℝ) (z : Profile (fun _ : Unit => α))
    (hg : DifferentiableAt ℝ g (z ())) (a : α) :
    pgrad (fun w : Profile (fun _ : Unit => α) => g (w ())) z () a = vgrad g (z ()) a := by
  have hproj : HasFDerivAt (fun w : Profile (fun _ : Unit => α) => w ())
      (ContinuousLinearMap.proj () : Profile (fun _ : Unit => α) →L[ℝ] (α → ℝ)) z :=
    hasFDerivAt_apply () z
  have := hg.hasFDerivAt.comp z hproj
  simp only [pgrad, vgrad]
  rw [show (fun w : Profile (fun _ : Unit => α) => g (w ())) = g ∘ fun w => w () from rfl,
    this.fderiv]
  simp

lemma tc_unit (x w : Profile (fun _ : Unit => α)) (hx : x ∈ mixedProfiles (fun _ : Unit => α))
    (h1 : ∀ i, ∑ a, w i a = 0) (h2 : ∀ i a, x i a = 0 → 0 ≤ w i a) :
    w ∈ tangentCone (mixedProfiles (fun _ : Unit => α)) x :=
  (tangentCone_criterion.{0, 0, _}).2 x w hx h1 h2

lemma pl2_unit (w : Profile (fun _ : Unit => α)) : pl2 w = l2 (w ()) := by
  simp [pl2, l2]

/-- **Regret of a single online-gradient-ascent learner** against a regular potential. -/
lemma regret1 (f : (α → ℝ) → ℝ) (hreg : LipschitzDifferentiableS f ∧ IsTangentialS f)
    (hdiff : ∀ y, DifferentiableAt ℝ f y) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ (G : ℝ) (T : ℕ), 1 ≤ T → ∀ (η : ℕ → ℝ) (p y : ℕ → α → ℝ),
      y 1 ∈ stdSimplex ℝ α → (∀ t ∈ Icc 1 T, 0 < η t) →
      (∀ s ∈ Icc 1 T, ∀ t ∈ Icc 1 T, s ≤ t → η t ≤ η s) →
      (∀ t ∈ Icc 1 T, l2 (p t) ≤ G) →
      (∀ t ∈ Icc 1 T, IsSimplexProj (y t + η t • p t) (y (t + 1))) →
      ∑ t ∈ Icc 1 T, dotp (vgrad f (y t)) (p t) ≤ M / η T + 2 * L * G ^ 2 * ∑ t ∈ Icc 1 T, η t := by
  obtain ⟨⟨L, hLd, hL⟩, htan⟩ := hreg
  have hcont : ContinuousOn f (stdSimplex ℝ α) := fun y _ => (hdiff y).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_stdSimplex ℝ α).exists_bound_of_continuousOn hcont
  refine ⟨2 * |B|, |L|, by positivity, abs_nonneg _, fun G T hT η p y hy1 hη hmono hp hproj => ?_⟩
  set H : Profile (fun _ : Unit => α) → ℝ := fun w => f (w ()) with hHdef
  have hpg : ∀ z : Profile (fun _ : Unit => α), pgrad H z () = vgrad f (z ()) := by
    intro z; funext a; exact pgrad_unit _ z (hdiff _) a
  have hdiffH : ∀ z : Profile (fun _ : Unit => α), DifferentiableAt ℝ H z := by
    intro z
    have h1 : HasFDerivAt (fun w : Profile (fun _ : Unit => α) => w ())
        (ContinuousLinearMap.proj () : Profile (fun _ : Unit => α) →L[ℝ] (α → ℝ)) z :=
      hasFDerivAt_apply () z
    exact (hdiff (z ())).comp z h1.differentiableAt
  have hmemU : ∀ z : Profile (fun _ : Unit => α), z ∈ mixedProfiles (fun _ : Unit => α) ↔
      z () ∈ stdSimplex ℝ α := by
    intro z
    constructor
    · intro hz; exact hz ()
    · intro hz i; exact hz
  have htanH : IsTangentialP H := by
    intro z hz
    have hz' := (hmemU z).1 hz
    refine ⟨hdiffH z, ?_⟩
    have ht := (htan _ hz').2
    apply tc_unit z _ hz
    · intro i; rw [hpg]; exact tc_sum_zero ht hz'
    · intro i a ha; rw [hpg]; exact tc_nonneg ht a ha
  have hlipH : IsLipDiffP H |L| := by
    refine ⟨fun z _ => hdiffH z, ?_⟩
    intro y' hy z hz
    rw [pl2_unit, pl2_unit]
    simp only [Pi.sub_apply]
    rw [hpg, hpg]
    exact (hL _ ((hmemU y').1 hy) _ ((hmemU z).1 hz)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (l2_nonneg _))
  have hMH : ∀ y' ∈ mixedProfiles (fun _ : Unit => α), ∀ z ∈ mixedProfiles (fun _ : Unit => α),
      H y' - H z ≤ 2 * |B| := by
    intro y' hy z hz
    have h1 := hB _ ((hmemU y').1 hy); have h2 := hB _ ((hmemU z).1 hz)
    rw [Real.norm_eq_abs] at h1 h2
    have := le_abs_self B
    simp only [hHdef]
    linarith [le_abs_self (f (y' ())), neg_abs_le (f (z ()))]
  have key := oga_aggregate_regret H |L| (2 * |B|) G (abs_nonneg _)
    htanH hlipH hMH T hT η (fun t _ => p t) (fun t _ => y t) (fun _ => hy1)
    hη hmono (fun t ht => by rw [pl2_unit]; exact hp t ht)
    (fun t ht _ => hproj t ht)
  simp only [hpg, Fintype.univ_unit, sum_singleton] at key
  simpa [dotp] using key

lemma sq_le_sum_abs (w : α → ℝ) : ∑ a, w a ^ 2 ≤ (∑ a, |w a|) ^ 2 := by
  calc ∑ a, w a ^ 2 = ∑ a, |w a| ^ 2 := sum_congr rfl fun a _ => (sq_abs _).symm
    _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun a _ => abs_nonneg _

lemma l2_le_l1 (w : α → ℝ) : l2 w ≤ ∑ a, |w a| := by
  unfold l2
  rw [Real.sqrt_le_left (sum_nonneg fun a _ => abs_nonneg _)]
  exact sq_le_sum_abs w

end RG

lemma utilGrad_l2_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ) (i : ι) {x : Profile A}
    (hx : x ∈ mixedProfiles A) : l2 (utilGrad u i x) ≤ ∑ _ai : A i, ∑ a, |u i a| := by
  refine (RG.l2_le_l1 _).trans (sum_le_sum fun ai _ => ?_)
  unfold utilGrad
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun a _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun a _ _ => abs_nonneg (u i a))
  rw [abs_mul]
  have hp : |∏ j ∈ univ.erase i, x j (a j)| ≤ 1 := by
    rw [abs_prod]
    refine prod_le_one (fun j _ => abs_nonneg _) fun j _ => ?_
    rw [abs_of_nonneg ((hx j).1 _)]
    have := single_le_sum (f := x j) (fun b _ => (hx j).1 b) (mem_univ (a j))
    rw [(hx j).2] at this; exact this
  calc |∏ j ∈ univ.erase i, x j (a j)| * |u i a| ≤ 1 * |u i a| :=
        mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    _ = |u i a| := one_mul _

namespace ASM

open REG GLU

section W
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma differentiable_gS (S : Finset α) (c : α → ℝ) (y : α → ℝ) : DifferentiableAt ℝ (gS S c) y := by
  have h1 := RT.differentiable_hS S y
  have h2 : DifferentiableAt ℝ (fun z : α → ℝ => 1 - ∑ a, c a * z a) y := by fun_prop
  exact h1.mul h2

lemma dotp_sum (s : Finset ℕ) (f : ℕ → α → ℝ) (w : α → ℝ) :
    dotp (∑ l ∈ s, f l) w = ∑ l ∈ s, dotp (f l) w := by
  simp only [dotp, Finset.sum_apply, sum_mul]; exact sum_comm

/-- A weighted sum of potentials. -/
def wsum (s : Finset ℕ) (ε : ℕ → ℝ) (F : ℕ → (α → ℝ) → ℝ) : (α → ℝ) → ℝ :=
  fun z => ∑ l ∈ s, ε l * F l z

lemma wsum_reg (s : Finset ℕ) (ε : ℕ → ℝ) (hε : ∀ l, 0 ≤ ε l) (F : ℕ → (α → ℝ) → ℝ)
    (hF : ∀ l ∈ s, LipschitzDifferentiableS (F l) ∧ IsTangentialS (F l)) :
    LipschitzDifferentiableS (wsum s ε F) ∧ IsTangentialS (wsum s ε F) :=
  reg_sum s (fun l z => ε l * F l z) fun l hl => reg_mul (F l) (ε l) (hε l) (hF l hl)

lemma wsum_diff (s : Finset ℕ) (ε : ℕ → ℝ) (F : ℕ → (α → ℝ) → ℝ) (y : α → ℝ)
    (hF : ∀ l ∈ s, DifferentiableAt ℝ (F l) y) : DifferentiableAt ℝ (wsum s ε F) y :=
  differentiable_sum s (fun l z => ε l * F l z) y fun l hl => (hF l hl).const_mul (ε l)

lemma wsum_rate (s : Finset ℕ) (ε : ℕ → ℝ) (F : ℕ → (α → ℝ) → ℝ) (y w : α → ℝ)
    (hF : ∀ l ∈ s, DifferentiableAt ℝ (F l) y) :
    dotp (vgrad (wsum s ε F) y) w = ∑ l ∈ s, ε l * dotp (vgrad (F l) y) w := by
  have h := vgrad_sum s (fun l z => ε l * F l z) y fun l hl => (hF l hl).const_mul (ε l)
  unfold wsum
  rw [h, dotp_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [REG.vgrad_mul (F l) (ε l) y (hF l hl), GLU.dotp_smul]

end W

section Main
variable {N : ℕ} (v : Fin N → ℕ) (p1 p2 : Fin N)

theorem part1 (K : ℕ) (lev : Fin (v p1) → ℕ) (C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l)
    (F : ℕ → (Fin (v p1) → ℝ) → ℝ) (G : ℕ → (Fin (v p2) → ℝ) → ℝ)
    (hF : ∀ l < K, LipschitzDifferentiableS (F l) ∧ IsTangentialS (F l))
    (hG : ∀ l < K, LipschitzDifferentiableS (G l) ∧ IsTangentialS (G l))
    (hdF : ∀ l < K, ∀ y, DifferentiableAt ℝ (F l) y)
    (hdG : ∀ l < K, ∀ y, DifferentiableAt ℝ (G l) y)
    (hlev : ∀ l < K, ∀ x ∈ mixedProfiles (fun i => Fin (v i)),
      ∑ b, x p1 b * ((if lev b = l then 1 else 0) - C l * (if lev b < l then 1 else 0)) ≤
        dotp (vgrad (F l) (x p1)) (utilGrad (fpaUtil v) p1 x) +
          dotp (vgrad (G l) (x p2)) (utilGrad (fpaUtil v) p2 x))
    (B : Finset (Fin (v p1))) (hB : ∀ b ∈ B, lev b < K) :
    ∃ (h1 : (Fin (v p1) → ℝ) → ℝ) (h2 : (Fin (v p2) → ℝ) → ℝ),
      (LipschitzDifferentiableS h1 ∧ IsTangentialS h1) ∧
      (LipschitzDifferentiableS h2 ∧ IsTangentialS h2) ∧
      (∀ y, DifferentiableAt ℝ h1 y) ∧ (∀ y, DifferentiableAt ℝ h2 y) ∧
      ∀ x ∈ mixedProfiles (fun i => Fin (v i)), ∑ b ∈ B, x p1 b ≤
          dotp (vgrad h1 (x p1)) (utilGrad (fpaUtil v) p1 x) +
            dotp (vgrad h2 (x p2)) (utilGrad (fpaUtil v) p2 x) := by
  set ε : ℕ → ℝ := fun l => (1 + ∑ l' ∈ range K, C l') ^ (K - 1 - l) with hεdef
  have hε : ∀ l, 0 ≤ ε l := fun l =>
    (pow_pos (by linarith [sum_nonneg fun l (_ : l ∈ range K) => hC l]) _).le
  refine ⟨wsum (range K) ε F, wsum (range K) ε G,
    wsum_reg _ ε hε F fun l hl => hF l (mem_range.1 hl),
    wsum_reg _ ε hε G fun l hl => hG l (mem_range.1 hl),
    fun y => wsum_diff _ ε F y fun l hl => hdF l (mem_range.1 hl) y,
    fun y => wsum_diff _ ε G y fun l hl => hdG l (mem_range.1 hl) y, fun x hx => ?_⟩
  rw [wsum_rate _ ε F _ _ fun l hl => hdF l (mem_range.1 hl) _,
    wsum_rate _ ε G _ _ fun l hl => hdG l (mem_range.1 hl) _, ← sum_add_distrib]
  calc ∑ b ∈ B, x p1 b = ∑ b ∈ B, x p1 b * (if lev b < K then 1 else 0) :=
        sum_congr rfl fun b hb => by rw [if_pos (hB b hb), mul_one]
    _ ≤ ∑ b, x p1 b * (if lev b < K then 1 else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ =>
          mul_nonneg ((hx p1).1 b) (by split_ifs <;> norm_num)
    _ ≤ _ := combine K lev C hC (x p1) (fun b => (hx p1).1 b) _ (fun l hl => hlev l hl x hx)
    _ = _ := sum_congr rfl fun l _ => by ring

theorem part2 (hp1 : p1.val = 0) (hp2 : p2.val = 1)
    (h1 : (Fin (v p1) → ℝ) → ℝ) (h2 : (Fin (v p2) → ℝ) → ℝ)
    (hr1 : LipschitzDifferentiableS h1 ∧ IsTangentialS h1)
    (hr2 : LipschitzDifferentiableS h2 ∧ IsTangentialS h2)
    (hd1 : ∀ y, DifferentiableAt ℝ h1 y) (hd2 : ∀ y, DifferentiableAt ℝ h2 y)
    (B : Finset (Fin (v p1)))
    (hB : ∀ x ∈ mixedProfiles (fun i => Fin (v i)), ∑ b ∈ B, x p1 b ≤
          dotp (vgrad h1 (x p1)) (utilGrad (fpaUtil v) p1 x) +
            dotp (vgrad h2 (x p2)) (utilGrad (fpaUtil v) p2 x)) :
    ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ (η : Fin 2 → ℕ → ℝ) (x : ℕ → Profile (fun i => Fin (v i))),
      IsOGARun (fpaUtil v) (fpaBlocks N) η T x →
        (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, ∑ b ∈ B, x t p1 b ≤
          C * ∑ k : Fin 2, (1 / ((T : ℝ) * η k T) + (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η k t) := by
  obtain ⟨M1, L1, hM1, hL1, hreg1⟩ := RG.regret1 h1 hr1 hd1
  obtain ⟨M2, L2, hM2, hL2, hreg2⟩ := RG.regret1 h2 hr2 hd2
  set G1 : ℝ := ∑ _ai : Fin (v p1), ∑ a, |fpaUtil v p1 a| with hG1
  set G2 : ℝ := ∑ _ai : Fin (v p2), ∑ a, |fpaUtil v p2 a| with hG2
  refine ⟨M1 + M2 + 2 * L1 * G1 ^ 2 + 2 * L2 * G2 ^ 2, fun T hT η x hrun => ?_⟩
  obtain ⟨hX, hηpos, hηmono, hproj⟩ := hrun
  have hb1 : fpaBlocks N p1 = some 0 := by
    unfold fpaBlocks; rw [dif_pos (by omega)]; congr 1; exact Fin.ext (by simp [hp1])
  have hb2 : fpaBlocks N p2 = some 1 := by
    unfold fpaBlocks; rw [dif_pos (by omega)]; congr 1; exact Fin.ext (by simp [hp2])
  have hT1 : (1:ℕ) ∈ Icc 1 T := by simp; omega
  have hTT : T ∈ Icc 1 T := by simp; omega
  have r1 := hreg1 G1 T hT (η 0) (fun t => utilGrad (fpaUtil v) p1 (x t)) (fun t => x t p1)
    ((hX 1 hT1) p1) (hηpos 0) (hηmono 0) (fun t ht => utilGrad_l2_le _ _ (hX t ht))
    (fun t ht => hproj p1 0 hb1 t ht)
  have r2 := hreg2 G2 T hT (η 1) (fun t => utilGrad (fpaUtil v) p2 (x t)) (fun t => x t p2)
    ((hX 1 hT1) p2) (hηpos 1) (hηmono 1) (fun t ht => utilGrad_l2_le _ _ (hX t ht))
    (fun t ht => hproj p2 1 hb2 t ht)
  have hsum : ∑ t ∈ Icc 1 T, ∑ b ∈ B, x t p1 b ≤
      ∑ t ∈ Icc 1 T, dotp (vgrad h1 (x t p1)) (utilGrad (fpaUtil v) p1 (x t)) +
        ∑ t ∈ Icc 1 T, dotp (vgrad h2 (x t p2)) (utilGrad (fpaUtil v) p2 (x t)) := by
    rw [← sum_add_distrib]; exact sum_le_sum fun t ht => hB (x t) (hX t ht)
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have he0 : 0 < η 0 T := hηpos 0 T hTT
  have he1 : 0 < η 1 T := hηpos 1 T hTT
  have hS0 : 0 ≤ ∑ t ∈ Icc 1 T, η 0 t := sum_nonneg fun t ht => (hηpos 0 t ht).le
  have hS1 : 0 ≤ ∑ t ∈ Icc 1 T, η 1 t := sum_nonneg fun t ht => (hηpos 1 t ht).le
  have hG1n : 0 ≤ 2 * L1 * G1 ^ 2 := by positivity
  have hG2n : 0 ≤ 2 * L2 * G2 ^ 2 := by positivity
  rw [Fin.sum_univ_two]
  have key := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add r1 r2))
    (by positivity : (0:ℝ) ≤ 1 / (T:ℝ))
  refine key.trans (le_of_sub_nonneg ?_)
  set C := M1 + M2 + 2 * L1 * G1 ^ 2 + 2 * L2 * G2 ^ 2
  have hid : C * (1 / ((T:ℝ) * η 0 T) + 1 / (T:ℝ) * ∑ t ∈ Icc 1 T, η 0 t +
      (1 / ((T:ℝ) * η 1 T) + 1 / (T:ℝ) * ∑ t ∈ Icc 1 T, η 1 t)) -
      1 / (T:ℝ) * (M1 / η 0 T + 2 * L1 * G1 ^ 2 * ∑ t ∈ Icc 1 T, η 0 t +
        (M2 / η 1 T + 2 * L2 * G2 ^ 2 * ∑ t ∈ Icc 1 T, η 1 t)) =
      (C - M1) * (1 / ((T:ℝ) * η 0 T)) + (C - 2 * L1 * G1 ^ 2) * (1 / (T:ℝ) * ∑ t ∈ Icc 1 T, η 0 t) +
      (C - M2) * (1 / ((T:ℝ) * η 1 T)) + (C - 2 * L2 * G2 ^ 2) * (1 / (T:ℝ) * ∑ t ∈ Icc 1 T, η 1 t) := by
    ring
  rw [hid]
  have c1 : 0 ≤ C - M1 := by linarith
  have c2 : 0 ≤ C - 2 * L1 * G1 ^ 2 := by linarith
  have c3 : 0 ≤ C - M2 := by linarith
  have c4 : 0 ≤ C - 2 * L2 * G2 ^ 2 := by linarith
  have := mul_nonneg c1 (by positivity : (0:ℝ) ≤ 1 / ((T:ℝ) * η 0 T))
  have := mul_nonneg c2 (by positivity : (0:ℝ) ≤ 1 / (T:ℝ) * ∑ t ∈ Icc 1 T, η 0 t)
  have := mul_nonneg c3 (by positivity : (0:ℝ) ≤ 1 / ((T:ℝ) * η 1 T))
  have := mul_nonneg c4 (by positivity : (0:ℝ) ≤ 1 / (T:ℝ) * ∑ t ∈ Icc 1 T, η 1 t)
  linarith

end Main

end ASM

namespace R52

open REG GLU C52

/-- The lower set `{b ≤ ℓ}` of bids. -/
def L (n l : ℕ) : Finset (Fin n) := univ.filter (fun b : Fin n => b.val ≤ l)

noncomputable def cf (n l : ℕ) (k : ℕ) : ℝ :=
  if k ≤ l then 0 else if k = l + 1 then 1 / 2 else -1 / (2 * ((n : ℝ) - l - 2))

/-- The vector `c` of Proposition 5.2. -/
noncomputable def c (n l : ℕ) : Fin n → ℝ := fun b => cf n l b.val

lemma c_sum (n l : ℕ) (hl : l + 2 < n) : ∑ b, c n l b = 0 := by
  unfold c
  rw [Fin.sum_univ_eq_sum_range (cf n l) n, ← sum_range_add_sum_Ico _ (show l + 2 ≤ n by omega),
    sum_range_succ]
  have h0 : ∑ k ∈ range (l + 1), cf n l k = 0 :=
    sum_eq_zero fun k hk => by have := mem_range.1 hk; simp [cf, show k ≤ l by omega]
  have h1 : cf n l (l + 1) = 1 / 2 := by simp [cf]
  have h2 : ∑ k ∈ Ico (l + 2) n, cf n l k = ∑ k ∈ Ico (l + 2) n, (-1 / (2 * ((n : ℝ) - l - 2))) :=
    sum_congr rfl fun k hk => by
      have := mem_Ico.1 hk; rw [cf, if_neg (by omega), if_neg (by omega)]
  rw [h0, h1, h2, sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hc : ((n - (l + 2) : ℕ) : ℝ) = (n : ℝ) - l - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc]
  have hpos : (0:ℝ) < (n : ℝ) - l - 2 := by
    have : ((l + 2 : ℕ) : ℝ) < n := by exact_mod_cast hl
    push_cast at this; linarith
  field_simp; ring

lemma L_ssub (n l : ℕ) (hl : l + 1 < n) : L n l ⊂ univ := by
  refine ssubset_univ_iff.2 fun h => ?_
  have : (⟨n - 1, by omega⟩ : Fin n) ∈ L n l := h ▸ mem_univ _
  simp only [L, mem_filter, mem_univ, true_and] at this; omega

lemma regG (n l : ℕ) (hl : l + 2 < n) (β : ℝ) (hβ : 0 ≤ β) :
    (LipschitzDifferentiableS (fun z => β * gS (L n l) (c n l) z) ∧
      IsTangentialS (fun z => β * gS (L n l) (c n l) z)) ∧
    ∀ y, DifferentiableAt ℝ (fun z => β * gS (L n l) (c n l) z) y := by
  refine ⟨reg_mul _ β hβ (reg_gS (L n l) (L_ssub n l (by omega)) (c n l) ?_ (c_sum n l hl) ?_),
    fun y => (ASM.differentiable_gS _ _ y).const_mul β⟩
  · intro a ha
    simp only [L, mem_filter, mem_univ, true_and] at ha
    simp [c, cf, ha]
  · intro a ha
    simp only [L, mem_filter, mem_univ, true_and, not_le] at ha
    have hcard : ((univ \ L n l).card : ℝ) = (n : ℝ) - l - 1 := card_compl_le n l (by omega)
    rw [hcard]
    have hn : ((l + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show l + 3 ≤ n by omega)
    push_cast at hn
    simp only [c, cf, if_neg (show ¬ a.val ≤ l by omega)]
    split_ifs with h
    · constructor
      · have : (0:ℝ) < (n : ℝ) - l - 1 + 1 := by linarith
        have : -2 / ((n : ℝ) - l - 1 + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) this
        linarith
      · norm_num
    · constructor
      · rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · have : (0:ℝ) < 2 * ((n : ℝ) - l - 2) := by linarith
        have : -1 / (2 * ((n : ℝ) - l - 2)) < 0 := div_neg_of_neg_of_pos (by norm_num) this
        linarith

lemma regF (n l : ℕ) (hl : l + 1 < n) (α : ℝ) (hα : 0 ≤ α) :
    (LipschitzDifferentiableS (fun z => α * hS (L n l) z) ∧
      IsTangentialS (fun z => α * hS (L n l) z)) ∧
    ∀ y, DifferentiableAt ℝ (fun z => α * hS (L n l) z) y :=
  ⟨reg_mul _ α hα (reg_hS _ (L_ssub n l hl)), fun y => (RT.differentiable_hS _ y).const_mul α⟩

lemma regH {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (hS' : S ⊂ univ) (a : ℝ)
    (ha : 0 ≤ a) :
    (LipschitzDifferentiableS (fun z => a * hS S z) ∧ IsTangentialS (fun z => a * hS S z)) ∧
    ∀ y, DifferentiableAt ℝ (fun z => a * hS S z) y :=
  ⟨reg_mul _ a ha (reg_hS _ hS'), fun y => (RT.differentiable_hS _ y).const_mul a⟩

lemma dot_mul {α : Type*} [Fintype α] [DecidableEq α] (f : (α → ℝ) → ℝ) (a : ℝ) (y w : α → ℝ)
    (hf : DifferentiableAt ℝ f y) :
    dotp (vgrad (fun z => a * f z) y) w = a * dotp (vgrad f y) w := by
  rw [REG.vgrad_mul f a y hf, GLU.dotp_smul]

noncomputable def al (N v1 : ℕ) : ℝ := 2 * N * v1
noncomputable def be (N v1 : ℕ) : ℝ := 2 * al N v1 * v1 + 32
noncomputable def Cc (N v1 : ℕ) : ℝ := al N v1 * v1 + 2 * be N v1 * v1

lemma al_nonneg (N v1 : ℕ) : 0 ≤ al N v1 := by unfold al; positivity
lemma be_nonneg (N v1 : ℕ) : 0 ≤ be N v1 := by unfold be; have := al_nonneg N v1; positivity
lemma Cc_nonneg (N v1 : ℕ) : 0 ≤ Cc N v1 := by
  unfold Cc; have := al_nonneg N v1; have := be_nonneg N v1; positivity

variable {N : ℕ} (v : Fin N → ℕ) (p1 p2 : Fin N)

/-- The level inequality of Proposition 5.2 (corrected constants), for an abstract level map
which agrees with the bid below level `ℓ`. -/
lemma level (hN : 2 ≤ N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2)
    (hv21 : v p2 ≤ v p1) (l : ℕ) (hl : l + 2 < v p2) (lev : Fin (v p1) → ℕ)
    (hlev : ∀ b, (lev b = l ↔ b.val = l) ∧ (lev b < l ↔ b.val < l))
    (x : Profile (fun i => Fin (v i))) (hx : x ∈ mixedProfiles (fun i => Fin (v i))) :
    ∑ b, x p1 b * ((if lev b = l then 1 else 0) - Cc N (v p1) * (if lev b < l then 1 else 0)) ≤
      dotp (vgrad (fun z => al N (v p1) * hS (L (v p1) l) z) (x p1)) (utilGrad (fpaUtil v) p1 x) +
        dotp (vgrad (fun z => be N (v p1) * gS (L (v p2) l) (c (v p2) l) z) (x p2))
          (utilGrad (fpaUtil v) p2 x) := by
  rw [dot_mul _ _ _ _ (RT.differentiable_hS _ _), dot_mul _ _ _ _ (ASM.differentiable_gS _ _ _)]
  have h := GLU.lev52 v p1 p2 hN h12 hoth hv21 l hl (c (v p2) l) (fun b => rfl)
    (al N (v p1)) (be N (v p1)) (Cc N (v p1)) rfl rfl rfl x hx
  refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) h
  simp only [(hlev b).1, (hlev b).2]

end R52

namespace MAINL

open REG GLU C52 D5 R52

/-- Elimination levels of buyer 1's bids when `v₁ ≥ v₂ + 3`. -/
def levR2 (v2 b : ℕ) : ℕ := if b < v2 - 2 then b else if b = v2 then v2 - 2 + 1 else v2 - 2

/-- Elimination levels of buyer 1's bids when `v₁ = v₂ + 2`. -/
def levR3 (v2 b : ℕ) : ℕ :=
  if b < v2 - 2 then b else if b + 1 = v2 then v2 - 2 + 1 else if b = v2 then v2 - 2 + 2
  else v2 - 2

variable {N : ℕ} (v : Fin N → ℕ) (p1 p2 : Fin N)

lemma levH (T1 : Finset (Fin (v p1))) (T2 : Finset (Fin (v p2))) (α β : ℝ) (Ψ : Fin (v p1) → ℝ)
    (h : ∀ a, Ψ (a p1) ≤ α * devS v p1 T1 a + β * devS v p2 T2 a)
    (x : Profile (fun i => Fin (v i))) (hx : x ∈ mixedProfiles (fun i => Fin (v i))) :
    ∑ b, x p1 b * Ψ b ≤
      dotp (vgrad (fun z => α * hS T1 z) (x p1)) (utilGrad (fpaUtil v) p1 x) +
        dotp (vgrad (fun z => β * hS T2 z) (x p2)) (utilGrad (fpaUtil v) p2 x) := by
  rw [dot_mul _ _ _ _ (RT.differentiable_hS _ _), dot_mul _ _ _ _ (RT.differentiable_hS _ _)]
  exact GLU.levS v p1 p2 T1 T2 α β Ψ h x hx

lemma ptR2 (hN : 2 ≤ N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2) (hv2 : 1 ≤ v p2)
    (hv : v p2 + 3 ≤ v p1) (a : ∀ j, Fin (v j)) :
    (if levR2 (v p2) (a p1).val = v p2 - 2 then (1:ℝ) else 0) -
        (2 * v p1 + 3 * N * v p2) * (if levR2 (v p2) (a p1).val < v p2 - 2 then 1 else 0) ≤
      2 * devS v p1 (T1I v p1 p2 (by omega)) a + 3 * N * devS v p2 (T2I v p2) a := by
  have hd1 := devS_ge v p1 (T1I v p1 p2 (by omega)) a
  have hd2 := devS_ge v p2 (T2I v p2) a
  have m2 : 3 * N * (-(v p2 : ℝ)) ≤ 3 * N * devS v p2 (T2I v p2) a :=
    mul_le_mul_of_nonneg_left hd2 (by positivity)
  by_cases h1 : (a p1).val < v p2 - 2
  · have e : levR2 (v p2) (a p1).val = (a p1).val := by simp [levR2, h1]
    rw [e, if_neg (by omega), if_pos h1]; linarith
  · have hci := caseI v p1 p2 h12 hoth hN hv2 (by omega) a (Or.inr ⟨hv, by omega⟩)
    by_cases h2 : (a p1).val = v p2
    · have e : levR2 (v p2) (a p1).val = v p2 - 2 + 1 := by simp [levR2, h1, h2]
      rw [e, if_neg (by omega), if_neg (by omega)]
      rw [if_neg (not_not.2 h2)] at hci; linarith
    · have e : levR2 (v p2) (a p1).val = v p2 - 2 := by simp [levR2, h1, h2]
      rw [e, if_pos rfl, if_neg (lt_irrefl _)]
      rw [if_pos h2] at hci; linarith

lemma ptR3A (hN : 2 ≤ N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2) (hv2 : 1 ≤ v p2)
    (hv : v p1 = v p2 + 2) (a : ∀ j, Fin (v j)) :
    (if levR3 (v p2) (a p1).val = v p2 - 2 then (1:ℝ) else 0) -
        (2 * N * v p1 + (3 * N + 1) * v p2) *
          (if levR3 (v p2) (a p1).val < v p2 - 2 then 1 else 0) ≤
      2 * N * devS v p1 (T1A v p1 p2) a + (3 * N + 1) * devS v p2 (T2I v p2) a := by
  have hd1 := devS_ge v p1 (T1A v p1 p2) a
  have hd2 := devS_ge v p2 (T2I v p2) a
  have m1 : 2 * N * (-(v p1 : ℝ)) ≤ 2 * N * devS v p1 (T1A v p1 p2) a :=
    mul_le_mul_of_nonneg_left hd1 (by positivity)
  have m2 : (3 * N + 1) * (-(v p2 : ℝ)) ≤ (3 * N + 1) * devS v p2 (T2I v p2) a :=
    mul_le_mul_of_nonneg_left hd2 (by positivity)
  have hlt := (a p1).isLt
  by_cases h1 : (a p1).val < v p2 - 2
  · have e : levR3 (v p2) (a p1).val = (a p1).val := by simp [levR3, h1]
    rw [e, if_neg (by omega), if_pos h1]; linarith
  · have hci := caseIIA v p1 p2 h12 hoth hN hv2 hv a (by omega)
    by_cases h2 : (a p1).val + 1 = v p2
    · have e : levR3 (v p2) (a p1).val = v p2 - 2 + 1 := by simp [levR3, h1, h2]
      rw [e, if_neg (by omega), if_neg (by omega)]
      rw [if_neg (by omega)] at hci; linarith
    · by_cases h3 : (a p1).val = v p2
      · have e : levR3 (v p2) (a p1).val = v p2 - 2 + 2 := by simp [levR3, h1, h2, h3]
        rw [e, if_neg (by omega), if_neg (by omega)]
        rw [if_neg (by omega)] at hci; linarith
      · have e : levR3 (v p2) (a p1).val = v p2 - 2 := by simp [levR3, h1, h2, h3]
        rw [e, if_pos rfl, if_neg (lt_irrefl _)]
        rw [if_pos (by omega)] at hci; linarith

lemma ptR3B (hN : 2 ≤ N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2) (hv2 : 1 ≤ v p2)
    (hv : v p1 = v p2 + 2) (a : ∀ j, Fin (v j)) :
    (if levR3 (v p2) (a p1).val = v p2 - 2 + 1 then (1:ℝ) else 0) -
        (2 * v p1 + 3 * N * v p2) * (if levR3 (v p2) (a p1).val < v p2 - 2 + 1 then 1 else 0) ≤
      2 * devS v p1 (T1I v p1 p2 (by omega)) a + 3 * N * devS v p2 (T2I v p2) a := by
  have hd1 := devS_ge v p1 (T1I v p1 p2 (by omega)) a
  have hd2 := devS_ge v p2 (T2I v p2) a
  have m2 : 3 * N * (-(v p2 : ℝ)) ≤ 3 * N * devS v p2 (T2I v p2) a :=
    mul_le_mul_of_nonneg_left hd2 (by positivity)
  have hlt := (a p1).isLt
  by_cases h1 : (a p1).val < v p2 - 2
  · have e : levR3 (v p2) (a p1).val = (a p1).val := by simp [levR3, h1]
    rw [e, if_neg (by omega), if_pos (by omega)]; linarith
  · by_cases h2 : (a p1).val + 1 = v p2
    · have hci := caseI v p1 p2 h12 hoth hN hv2 (by omega) a (Or.inl (by omega))
      have e : levR3 (v p2) (a p1).val = v p2 - 2 + 1 := by simp [levR3, h1, h2]
      rw [e, if_pos rfl, if_neg (lt_irrefl _)]
      rw [if_pos (by omega)] at hci; linarith
    · by_cases h3 : (a p1).val = v p2
      · have hci := caseI v p1 p2 h12 hoth hN hv2 (by omega) a (Or.inl (by omega))
        have e : levR3 (v p2) (a p1).val = v p2 - 2 + 2 := by simp [levR3, h1, h2, h3]
        rw [e, if_neg (by omega), if_neg (by omega)]
        rw [if_neg (not_not.2 h3)] at hci; linarith
      · have e : levR3 (v p2) (a p1).val = v p2 - 2 := by simp [levR3, h1, h2, h3]
        rw [e, if_neg (by omega), if_pos (by omega)]; linarith

end MAINL

namespace MAINR

open REG GLU C52 D5 R52 MAINL

lemma compat2 (v2 l b : ℕ) (hl : l < v2 - 2) :
    (levR2 v2 b = l ↔ b = l) ∧ (levR2 v2 b < l ↔ b < l) := by
  unfold levR2; split_ifs <;> omega

lemma compat3 (v2 l b : ℕ) (hl : l < v2 - 2) :
    (levR3 v2 b = l ↔ b = l) ∧ (levR3 v2 b < l ↔ b < l) := by
  unfold levR3; split_ifs <;> omega

variable {N : ℕ} (v : Fin N → ℕ) (p1 p2 : Fin N)

lemma T1I_ssub (hv : v p2 < v p1) : T1I v p1 p2 hv ⊂ univ := by
  refine ssubset_univ_iff.2 fun h => ?_
  have : (⟨v p2, hv⟩ : Fin (v p1)) ∈ T1I v p1 p2 hv := h ▸ mem_univ _
  simp [T1I] at this

lemma T2I_ssub (hv2 : 1 ≤ v p2) : T2I v p2 ⊂ univ := by
  refine ssubset_univ_iff.2 fun h => ?_
  have : (⟨v p2 - 1, by omega⟩ : Fin (v p2)) ∈ T2I v p2 := h ▸ mem_univ _
  simp [T2I] at this; omega

lemma T1A_ssub (hv : v p2 < v p1) : T1A v p1 p2 ⊂ univ := by
  refine ssubset_univ_iff.2 fun h => ?_
  have : (⟨v p2, hv⟩ : Fin (v p1)) ∈ T1A v p1 p2 := h ▸ mem_univ _
  simp [T1A] at this

/-- The conclusion of Part 1, with differentiability everywhere recorded for Part 2. -/
def Concl (B : Finset (Fin (v p1))) : Prop :=
  ∃ (h1 : (Fin (v p1) → ℝ) → ℝ) (h2 : (Fin (v p2) → ℝ) → ℝ),
      (LipschitzDifferentiableS h1 ∧ IsTangentialS h1) ∧
      (LipschitzDifferentiableS h2 ∧ IsTangentialS h2) ∧
      (∀ y, DifferentiableAt ℝ h1 y) ∧ (∀ y, DifferentiableAt ℝ h2 y) ∧
      ∀ x ∈ mixedProfiles (fun i => Fin (v i)), ∑ b ∈ B, x p1 b ≤
          dotp (vgrad h1 (x p1)) (utilGrad (fpaUtil v) p1 x) +
            dotp (vgrad h2 (x p2)) (utilGrad (fpaUtil v) p2 x)

lemma regime1 (hN : 2 ≤ N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2)
    (hv21 : v p2 ≤ v p1) :
    Concl v p1 p2 (univ.filter (fun b : Fin (v p1) => b.val + 2 < v p2)) :=
  ASM.part1 v p1 p2 (v p2 - 2) (fun b => b.val) (fun _ => Cc N (v p1)) (fun _ => Cc_nonneg _ _)
    (fun l z => al N (v p1) * hS (L (v p1) l) z)
    (fun l z => be N (v p1) * gS (L (v p2) l) (c (v p2) l) z)
    (fun l hl => (regF (v p1) l (by omega) _ (al_nonneg _ _)).1)
    (fun l hl => (regG (v p2) l (by omega) _ (be_nonneg _ _)).1)
    (fun l hl => (regF (v p1) l (by omega) _ (al_nonneg _ _)).2)
    (fun l hl => (regG (v p2) l (by omega) _ (be_nonneg _ _)).2)
    (fun l hl x hx => level v p1 p2 hN h12 hoth hv21 l (by omega) (fun b => b.val)
      (fun b => ⟨Iff.rfl, Iff.rfl⟩) x hx)
    _ (fun b hb => by simp only [mem_filter, mem_univ, true_and] at hb; omega)

lemma regime2 (hN : 2 ≤ N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2)
    (hv2 : 1 ≤ v p2) (hv : v p2 + 3 ≤ v p1) :
    Concl v p1 p2 (univ.filter (fun b : Fin (v p1) => b.val ≠ v p2)) := by
  have hv21 : v p2 ≤ v p1 := by omega
  refine ASM.part1 v p1 p2 (v p2 - 2 + 1) (fun b => levR2 (v p2) b.val)
    (fun l => if l < v p2 - 2 then Cc N (v p1) else 2 * v p1 + 3 * N * v p2)
    (fun l => by (try dsimp only); split_ifs; exacts [Cc_nonneg _ _, by positivity])
    (fun l => if l < v p2 - 2 then (fun z => al N (v p1) * hS (L (v p1) l) z)
      else (fun z => 2 * hS (T1I v p1 p2 (by omega)) z))
    (fun l => if l < v p2 - 2 then (fun z => be N (v p1) * gS (L (v p2) l) (c (v p2) l) z)
      else (fun z => (3 * N : ℝ) * hS (T2I v p2) z))
    ?_ ?_ ?_ ?_ ?_ _ ?_
  · intro l hl; (try dsimp only); split_ifs with h
    · exact (regF (v p1) l (by omega) _ (al_nonneg _ _)).1
    · exact (regH _ (T1I_ssub v p1 p2 _) 2 (by norm_num)).1
  · intro l hl; (try dsimp only); split_ifs with h
    · exact (regG (v p2) l (by omega) _ (be_nonneg _ _)).1
    · exact (regH _ (T2I_ssub v p2 hv2) _ (by positivity)).1
  · intro l hl; (try dsimp only); split_ifs with h
    · exact (regF (v p1) l (by omega) _ (al_nonneg _ _)).2
    · exact (regH _ (T1I_ssub v p1 p2 _) 2 (by norm_num)).2
  · intro l hl; (try dsimp only); split_ifs with h
    · exact (regG (v p2) l (by omega) _ (be_nonneg _ _)).2
    · exact (regH _ (T2I_ssub v p2 hv2) _ (by positivity)).2
  · intro l hl x hx; (try dsimp only); split_ifs with h
    · exact level v p1 p2 hN h12 hoth hv21 l (by omega) _
        (fun b => compat2 (v p2) l b.val h) x hx
    · have hl' : l = v p2 - 2 := by omega
      subst hl'
      exact levH v p1 p2 _ _ _ _ _ (fun a => ptR2 v p1 p2 hN h12 hoth hv2 hv a) x hx
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    show levR2 (v p2) b.val < v p2 - 2 + 1
    unfold levR2; split_ifs <;> omega

lemma regime3 (hN : 2 ≤ N) (h12 : p1 ≠ p2) (hoth : ∀ j, j ≠ p1 → v j ≤ v p2)
    (hv2 : 1 ≤ v p2) (hv : v p1 = v p2 + 2) :
    Concl v p1 p2 (univ.filter (fun b : Fin (v p1) => b.val ≠ v p2)) := by
  have hv21 : v p2 ≤ v p1 := by omega
  refine ASM.part1 v p1 p2 (v p2 - 2 + 2) (fun b => levR3 (v p2) b.val)
    (fun l => if l < v p2 - 2 then Cc N (v p1) else if l = v p2 - 2 then
      2 * N * v p1 + (3 * N + 1) * v p2 else 2 * v p1 + 3 * N * v p2)
    (fun l => by (try dsimp only); split_ifs; exacts [Cc_nonneg _ _, by positivity, by positivity])
    (fun l => if l < v p2 - 2 then (fun z => al N (v p1) * hS (L (v p1) l) z)
      else if l = v p2 - 2 then (fun z => (2 * N : ℝ) * hS (T1A v p1 p2) z)
      else (fun z => 2 * hS (T1I v p1 p2 (by omega)) z))
    (fun l => if l < v p2 - 2 then (fun z => be N (v p1) * gS (L (v p2) l) (c (v p2) l) z)
      else if l = v p2 - 2 then (fun z => (3 * N + 1 : ℝ) * hS (T2I v p2) z)
      else (fun z => (3 * N : ℝ) * hS (T2I v p2) z))
    ?_ ?_ ?_ ?_ ?_ _ ?_
  · intro l hl; (try dsimp only); split_ifs with h h'
    · exact (regF (v p1) l (by omega) _ (al_nonneg _ _)).1
    · exact (regH _ (T1A_ssub v p1 p2 (by omega)) _ (by positivity)).1
    · exact (regH _ (T1I_ssub v p1 p2 _) 2 (by norm_num)).1
  · intro l hl; (try dsimp only); split_ifs with h h'
    · exact (regG (v p2) l (by omega) _ (be_nonneg _ _)).1
    · exact (regH _ (T2I_ssub v p2 hv2) _ (by positivity)).1
    · exact (regH _ (T2I_ssub v p2 hv2) _ (by positivity)).1
  · intro l hl; (try dsimp only); split_ifs with h h'
    · exact (regF (v p1) l (by omega) _ (al_nonneg _ _)).2
    · exact (regH _ (T1A_ssub v p1 p2 (by omega)) _ (by positivity)).2
    · exact (regH _ (T1I_ssub v p1 p2 _) 2 (by norm_num)).2
  · intro l hl; (try dsimp only); split_ifs with h h'
    · exact (regG (v p2) l (by omega) _ (be_nonneg _ _)).2
    · exact (regH _ (T2I_ssub v p2 hv2) _ (by positivity)).2
    · exact (regH _ (T2I_ssub v p2 hv2) _ (by positivity)).2
  · intro l hl x hx; (try dsimp only); split_ifs with h h'
    · exact level v p1 p2 hN h12 hoth hv21 l (by omega) _
        (fun b => compat3 (v p2) l b.val h) x hx
    · subst h'
      exact levH v p1 p2 _ _ _ _ _ (fun a => ptR3A v p1 p2 hN h12 hoth hv2 hv a) x hx
    · have hl' : l = v p2 - 2 + 1 := by omega
      subst hl'
      exact levH v p1 p2 _ _ _ _ _ (fun a => ptR3B v p1 p2 hN h12 hoth hv2 hv a) x hx
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    show levR3 (v p2) b.val < v p2 - 2 + 2
    unfold levR3; split_ifs <;> omega

end MAINR

open MAINR in
theorem solution (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℕ) (hv : ∀ i, 1 ≤ v i)
    (hmono : Antitone v) (p1 p2 : Fin N) (hp1 : p1.val = 0) (hp2 : p2.val = 1)
    (hv1 : 2 ≤ v p1)
    (B1' : Finset (Fin (v p1)))
    (hB1' : B1' = if v p1 ≤ v p2 + 1
      then univ.filter (fun b : Fin (v p1) => b.val + 2 < v p2)
      else univ.filter (fun b : Fin (v p1) => b.val ≠ v p2)) :
    (∃ (h1 : (Fin (v p1) → ℝ) → ℝ) (h2 : (Fin (v p2) → ℝ) → ℝ),
      LipschitzDifferentiableS h1 ∧ IsTangentialS h1 ∧
      LipschitzDifferentiableS h2 ∧ IsTangentialS h2 ∧
      ∀ x ∈ mixedProfiles (fun i => Fin (v i)),
        ∑ b ∈ B1', x p1 b ≤
          dotp (vgrad h1 (x p1)) (utilGrad (fpaUtil v) p1 x) +
            dotp (vgrad h2 (x p2)) (utilGrad (fpaUtil v) p2 x)) ∧
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ (η : Fin 2 → ℕ → ℝ) (x : ℕ → Profile (fun i => Fin (v i))),
      IsOGARun (fpaUtil v) (fpaBlocks N) η T x →
        (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T,
            ∑ b ∈ univ.filter (fun b : Fin (v p1) =>
              b.val + 2 < v p2 ∨ v p2 < b.val), x t p1 b ≤
          C * ∑ k : Fin 2, (1 / ((T : ℝ) * η k T) + (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η k t)) := by
  have h12 : p1 ≠ p2 := fun h => by rw [h] at hp1; omega
  have hoth : ∀ j, j ≠ p1 → v j ≤ v p2 := fun j hj => by
    apply hmono
    rw [Fin.le_iff_val_le_val, hp2]
    have : j.val ≠ 0 := fun h0 => hj (Fin.ext (by rw [h0, hp1]))
    omega
  have hv21 : v p2 ≤ v p1 := hmono (by rw [Fin.le_iff_val_le_val, hp1]; omega)
  have hv2 : 1 ≤ v p2 := hv p2
  have P : Concl v p1 p2 B1' := by
    rw [hB1']
    split_ifs with hc
    · exact regime1 v p1 p2 hN h12 hoth hv21
    · by_cases h3 : v p1 = v p2 + 2
      · exact regime3 v p1 p2 hN h12 hoth hv2 h3
      · exact regime2 v p1 p2 hN h12 hoth hv2 (by omega)
  obtain ⟨h1, h2, hr1, hr2, hd1, hd2, hR⟩ := P
  refine ⟨⟨h1, h2, hr1.1, hr1.2, hr2.1, hr2.2, hR⟩, ?_⟩
  have hsub : univ.filter (fun b : Fin (v p1) => b.val + 2 < v p2 ∨ v p2 < b.val) ⊆ B1' := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    have := b.isLt
    rw [hB1']
    split_ifs with hc <;> simp only [mem_filter, mem_univ, true_and] <;> omega
  exact ASM.part2 v p1 p2 hp1 hp2 h1 h2 hr1 hr2 hd1 hd2 _ fun x hx =>
    (sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => (hx p1).1 b).trans (hR x hx)
