-- Prove2me | solution 1 for GeneralQPA.lemma_S4_25
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:48:37.404049+00:00
-- url     : https://prove2.me/submissions/e11450e3-9c1e-4750-a2a0-6fe8b644b3d7

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams
import Theorems.hex_b5.hex_93.Thm_GeneralQPA_lemma_S4_24

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open GeneralQPA
open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace W45b

variable {d : ℕ}

/-- shifted rows `x_j = ς_j - j` -/
noncomputable def xs (ς : YD d) (j : Fin d) : ℝ := (ς j : ℝ) - (j : ℝ)

lemma formula_eq (ς lam : YD d) (m : ℕ) (i : Fin d) :
    fSymbolSqFormula ς lam m i = (1 / (m : ℝ)) * (∏ j, (xs ς i - xs lam j)) /
      ∏ j ∈ Finset.univ.erase i, (xs ς i - xs ς j) := by
  unfold fSymbolSqFormula
  have h1 : ∏ j, ((ς i - lam j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ) = ∏ j, (xs ς i - xs lam j) :=
    Finset.prod_congr rfl (fun j _ => by unfold xs; push_cast; ring)
  have h2 : ∏ j ∈ Finset.univ.erase i, ((ς i - ς j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ) =
      ∏ j ∈ Finset.univ.erase i, (xs ς i - xs ς j) :=
    Finset.prod_congr rfl (fun j _ => by unfold xs; push_cast; ring)
  rw [h1, h2]

lemma xs_strict (ς : YD d) (hς : IsYD ς) {j j' : Fin d} (h : j < j') : xs ς j' < xs ς j := by
  unfold xs
  have h1 : ς j' ≤ ς j := hς (le_of_lt h)
  have h2 : (j : ℝ) < (j' : ℝ) := by exact_mod_cast h
  have h3 : (ς j' : ℝ) ≤ (ς j : ℝ) := by exact_mod_cast h1
  linarith

lemma xs_inj (ς : YD d) (hς : IsYD ς) : Function.Injective (xs ς) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd hab (ne_of_gt (xs_strict ς hς h))
  · exact absurd hab (ne_of_lt (xs_strict ς hς h))

/-- interlacing: for `j < i`, `x_i < y_j`; for `j > i`, `y_j < x_i` -/
lemma interlace_lt (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hlam : IsValidEnv ς lam m)
    {i j : Fin d} (h : j < i) : xs ς i < xs lam j := by
  have hj1 : j.val + 1 < d := by have := i.isLt; omega
  have h1 : ς (nextRow j hj1) ≤ lam j := hlam.2.1 j hj1
  have h2 : xs ς i ≤ xs ς (nextRow j hj1) := by
    rcases eq_or_lt_of_le (show nextRow j hj1 ≤ i from by
      show j.val + 1 ≤ i.val; omega) with h' | h'
    · rw [h']
    · exact le_of_lt (xs_strict ς hς h')
  have h3 : xs ς (nextRow j hj1) < xs lam j := by
    unfold xs nextRow
    have : ((ς ⟨j.val + 1, hj1⟩ : ℤ) : ℝ) ≤ (lam j : ℝ) := by exact_mod_cast h1
    simp only [Fin.val_mk]; push_cast; linarith
  linarith

lemma interlace_gt (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hlam : IsValidEnv ς lam m)
    {i j : Fin d} (h : i < j) : xs lam j < xs ς i := by
  have h1 : lam j ≤ ς j := hlam.1 j
  have h2 : xs lam j ≤ xs ς j := by
    unfold xs; have : (lam j : ℝ) ≤ (ς j : ℝ) := by exact_mod_cast h1
    linarith
  exact lt_of_le_of_lt h2 (xs_strict ς hς h)

lemma ratio_pos (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hlam : IsValidEnv ς lam m)
    {i j : Fin d} (hij : j ≠ i) : 0 < (xs ς i - xs lam j) / (xs ς i - xs ς j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · apply div_pos_of_neg_of_neg
    · linarith [interlace_lt ς lam hς m hlam h]
    · linarith [xs_strict ς hς h]
  · apply div_pos
    · linarith [interlace_gt ς lam hς m hlam h]
    · linarith [xs_strict ς hς h]

lemma formula_factor (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (i : Fin d) :
    fSymbolSqFormula ς lam m i = (1 / (m : ℝ)) * (xs ς i - xs lam i) *
      ∏ j ∈ Finset.univ.erase i, ((xs ς i - xs lam j) / (xs ς i - xs ς j)) := by
  rw [formula_eq, ← Finset.mul_prod_erase Finset.univ (fun j => xs ς i - xs lam j)
    (Finset.mem_univ i), Finset.prod_div_distrib]
  ring

lemma formula_nonneg (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hlam : IsValidEnv ς lam m) (i : Fin d) :
    0 ≤ fSymbolSqFormula ς lam m i := by
  rw [formula_factor ς lam hς m i]
  apply mul_nonneg
  · apply mul_nonneg
    · positivity
    · have : lam i ≤ ς i := hlam.1 i
      unfold xs; have : (lam i : ℝ) ≤ (ς i : ℝ) := by exact_mod_cast this
      linarith
  · exact Finset.prod_nonneg (fun j hj => le_of_lt (ratio_pos ς lam hς m hlam
      (Finset.ne_of_mem_erase hj)))

lemma formula_pos (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m) (hlam : IsValidEnv ς lam m)
    (i : Fin d) (hi : lam i < ς i) : 0 < fSymbolSqFormula ς lam m i := by
  rw [formula_factor ς lam hς m i]
  apply mul_pos
  · apply mul_pos
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      positivity
    · unfold xs; have : (lam i : ℝ) < (ς i : ℝ) := by exact_mod_cast hi
      linarith
  · exact Finset.prod_pos (fun j hj => ratio_pos ς lam hς m hlam (Finset.ne_of_mem_erase hj))

lemma formula_zero (ς lam : YD d) (m : ℕ) (i : Fin d) (hi : lam i = ς i) :
    fSymbolSqFormula ς lam m i = 0 := by
  rw [formula_eq, ← Finset.mul_prod_erase Finset.univ (fun j => xs ς i - xs lam j)
    (Finset.mem_univ i)]
  simp [xs, hi]

lemma fsq (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hlam : IsValidEnv ς lam m) (i : Fin d) :
    fSymbol ς lam m i ^ 2 = fSymbolSqFormula ς lam m i := by
  unfold fSymbol
  split_ifs with hr
  · exact Real.sq_sqrt (formula_nonneg ς lam hς m hlam i)
  · unfold RemovableAt at hr
    simp only [not_forall, not_le] at hr
    obtain ⟨h, hlt⟩ := hr
    have h1 : ς (nextRow i h) ≤ ς i := hς (show i ≤ nextRow i h from by
      show i.val ≤ i.val + 1; omega)
    have h2 : ς (nextRow i h) ≤ lam i := hlam.2.1 i h
    have h3 : lam i ≤ ς i := hlam.1 i
    have hli : lam i = ς i := by omega
    rw [formula_zero ς lam m i hli]; simp

lemma lagrange_sum (ς lam : YD d) (hς : IsYD ς) (hd : 0 < d) :
    ∑ i, (∏ j, (xs ς i - xs lam j)) / ∏ j ∈ Finset.univ.erase i, (xs ς i - xs ς j) =
      ∑ j, xs ς j - ∑ j, xs lam j := by
  classical
  set P : Polynomial ℝ := Lagrange.nodal Finset.univ (xs lam) - Lagrange.nodal Finset.univ (xs ς)
    with hP
  have hinj : Set.InjOn (xs ς) ((Finset.univ : Finset (Fin d)) : Set (Fin d)) :=
    (xs_inj ς hς).injOn
  have h1 : (Lagrange.nodal Finset.univ (xs lam)).degree = (Finset.univ : Finset (Fin d)).card :=
    Lagrange.degree_nodal
  have h2 : (Lagrange.nodal Finset.univ (xs ς)).degree = (Finset.univ : Finset (Fin d)).card :=
    Lagrange.degree_nodal
  have hdeg : P.degree < (Finset.univ : Finset (Fin d)).card := by
    have := Polynomial.degree_sub_lt_left (h1.trans h2.symm) Lagrange.nodal_ne_zero
      (by rw [(Lagrange.nodal_monic).leadingCoeff, (Lagrange.nodal_monic).leadingCoeff])
    rwa [h1] at this
  have hc := Lagrange.coeff_eq_sum hinj hdeg
  have heval : ∀ i, P.eval (xs ς i) = ∏ j, (xs ς i - xs lam j) := by
    intro i
    have hz : ∏ j, (xs ς i - xs ς j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    simp only [hP, Polynomial.eval_sub, Lagrange.eval_nodal, hz, sub_zero]
  have hpos : 0 < (Finset.univ : Finset (Fin d)).card := by simp [hd]
  have hcoef : P.coeff ((Finset.univ : Finset (Fin d)).card - 1) = ∑ j, xs ς j - ∑ j, xs lam j := by
    simp only [hP, Polynomial.coeff_sub, Lagrange.nodal_eq]
    rw [Polynomial.prod_X_sub_C_coeff_card_pred _ _ hpos,
      Polynomial.prod_X_sub_C_coeff_card_pred _ _ hpos]
    ring
  rw [← hcoef, hc]
  apply Finset.sum_congr rfl
  intro i _
  rw [heval]

lemma sum_formula (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m) (hlam : IsValidEnv ς lam m)
    (hd : 0 < d) : ∑ i, fSymbolSqFormula ς lam m i = 1 := by
  simp only [formula_eq]
  have hsum : ∑ j, xs ς j - ∑ j, xs lam j = (m : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have h3 := hlam.2.2
    have : ∑ j, (xs ς j - xs lam j) = ((∑ i, (ς i - lam i) : ℤ) : ℝ) := by
      push_cast; apply Finset.sum_congr rfl; intro j _; unfold xs; ring
    rw [this, h3]; push_cast; ring
  have hm' : (m : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                               linarith
  calc ∑ i, (1 / (m : ℝ)) * (∏ j, (xs ς i - xs lam j)) / ∏ j ∈ Finset.univ.erase i, (xs ς i - xs ς j)
      = (1 / (m : ℝ)) * ∑ i, (∏ j, (xs ς i - xs lam j)) /
          ∏ j ∈ Finset.univ.erase i, (xs ς i - xs ς j) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ = 1 := by rw [lagrange_sum ς lam hς hd, hsum]; field_simp

lemma sum_fsq (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m) (hlam : IsValidEnv ς lam m)
    (hd : 0 < d) : ∑ i, fSymbol ς lam m i ^ 2 = 1 := by
  simp only [fsq ς lam hς m hlam]
  exact sum_formula ς lam hς m hm hlam hd

/-! ## One-box moves -/

lemma move_valid (ς lam : YD d) (m : ℕ) (hlam : IsValidEnv ς lam m) (s t : Fin d) (hst : s ≠ t)
    (hs : ∀ h : s.val + 1 < d, ς (nextRow s h) < lam s) (ht : lam t < ς t) :
    IsValidEnv ς (lam - unitVec s + unitVec t) m := by
  obtain ⟨h1, h2, h3⟩ := hlam
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [Pi.add_apply, Pi.sub_apply, unitVec]
    by_cases his : i = s
    · subst his; simp [hst]; linarith [h1 i]
    · by_cases hit : i = t
      · subst hit; simp [his]; linarith
      · simp [his, hit]; exact h1 i
  · intro i h
    simp only [Pi.add_apply, Pi.sub_apply, unitVec]
    by_cases his : i = s
    · subst his; simp [hst]; have := hs h; linarith
    · by_cases hit : i = t
      · subst hit; simp [his]; linarith [h2 i h]
      · simp [his, hit]; exact h2 i h
  · have : ∑ i, (ς i - (lam - unitVec s + unitVec t) i) =
        ∑ i, (ς i - lam i) + ∑ i, unitVec s i - ∑ i, unitVec t i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this, h3]
    simp [unitVec]

lemma move_apply_ne (lam : YD d) (s t i : Fin d) (his : i ≠ s) (hit : i ≠ t) :
    (lam - unitVec s + unitVec t) i = lam i := by
  simp [unitVec, his, hit]

lemma move_apply_s (lam : YD d) (s t : Fin d) (hst : s ≠ t) :
    (lam - unitVec s + unitVec t) s = lam s - 1 := by
  simp [unitVec, hst]

lemma move_apply_t (lam : YD d) (s t : Fin d) (hst : s ≠ t) :
    (lam - unitVec s + unitVec t) t = lam t + 1 := by
  simp [unitVec, Ne.symm hst]

lemma fSymbol_nonneg (ς lam : YD d) (m : ℕ) (i : Fin d) : 0 ≤ fSymbol ς lam m i := by
  unfold fSymbol; split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_refl _

lemma fSymbol_zero (ς lam : YD d) (m : ℕ) (i : Fin d) (hi : lam i = ς i) : fSymbol ς lam m i = 0 := by
  unfold fSymbol; split_ifs
  · rw [formula_zero ς lam m i hi, Real.sqrt_zero]
  · rfl

/-- `F' ≥ F` cases of Lemma S4.24 (target `i`). -/
lemma move_ge (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m) (hlam : IsValidEnv ς lam m)
    (i s t : Fin d) (hst : s ≠ t) (hs : ∀ h : s.val + 1 < d, ς (nextRow s h) < lam s)
    (ht : lam t < ς t) (hc : (i ≤ s ∧ t < i) ∨ (i ≤ s ∧ s < t) ∨ (s < t ∧ t < i)) :
    fSymbol ς lam m i ≤ fSymbol ς (lam - unitVec s + unitVec t) m i ∧
      (fSymbol ς lam m i < fSymbol ς (lam - unitVec s + unitVec t) m i ∨
        (fSymbol ς lam m i = 0 ∧ fSymbol ς (lam - unitVec s + unitVec t) m i = 0)) :=
  (lemma_S4_24 ς lam hς m hm hlam i s t hst hs ht).2.1 hc

/-- `F' ≤ F` cases of Lemma S4.24 (target `i`). -/
lemma move_le (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m) (hlam : IsValidEnv ς lam m)
    (i s t : Fin d) (hst : s ≠ t) (hs : ∀ h : s.val + 1 < d, ς (nextRow s h) < lam s)
    (ht : lam t < ς t) (hc : (s < i ∧ i ≤ t) ∨ (s < i ∧ t < s) ∨ (t < s ∧ i ≤ t)) :
    fSymbol ς (lam - unitVec s + unitVec t) m i ≤ fSymbol ς lam m i :=
  ((lemma_S4_24 ς lam hς m hm hlam i s t hst hs ht).2.2 hc).1

/-! ## The overhang removal rule as the end point of the moves -/

lemma tele_sum (ς lam : YD d) (m : ℕ) (hlam : IsValidEnv ς lam m) (k s : Fin d) (hks : k ≤ s)
    (hk : ∀ l, l < k → lam l = ς l)
    (h1 : ∀ i (hi : i.val + 1 < d), k ≤ i → i < s → lam i = ς (nextRow i hi))
    (hafter : ∀ i, s < i → lam i = ς i) : lam s = ς k - m := by
  let r : ℕ → ℤ := fun n => if h : n < d then ς ⟨n, h⟩ - lam ⟨n, h⟩ else 0
  let sN : ℕ → ℤ := fun n => if h : n < d then ς ⟨n, h⟩ else 0
  have hks' : k.val ≤ s.val := hks
  have hsum : ∑ n ∈ Finset.range d, r n = m := by
    rw [← hlam.2.2, ← Fin.sum_univ_eq_sum_range r d]
    apply Finset.sum_congr rfl; intro i _
    simp only [r, dif_pos i.isLt, Fin.eta]
  have key : ∀ n, n ≤ d → ∑ j ∈ Finset.range n, r j =
      (if n ≤ k.val then 0 else if n ≤ s.val then sN k.val - sN n else sN k.val - lam s) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hnd : n < d := by omega
      rw [Finset.sum_range_succ, ih (by omega)]
      have hr : r n = ς ⟨n, hnd⟩ - lam ⟨n, hnd⟩ := by simp only [r, dif_pos hnd]
      rw [hr]
      by_cases ha : n + 1 ≤ k.val
      · have hl : lam ⟨n, hnd⟩ = ς ⟨n, hnd⟩ := hk _ (show n < k.val by omega)
        rw [if_pos (by omega), if_pos ha, hl]; ring
      · by_cases hb : n + 1 ≤ s.val
        · have hn1 : n + 1 < d := by have := s.isLt; omega
          have hl : lam ⟨n, hnd⟩ = ς (nextRow ⟨n, hnd⟩ hn1) :=
            h1 _ hn1 (show k.val ≤ n by omega) (show n < s.val by omega)
          rw [if_neg ha, if_pos hb, hl]
          have e1 : sN (n + 1) = ς (nextRow ⟨n, hnd⟩ hn1) := by
            simp only [sN, dif_pos hn1]; rfl
          rw [e1]
          by_cases hc : n ≤ k.val
          · rw [if_pos hc]
            have hnk : n = k.val := by omega
            have e2 : sN k.val = ς ⟨n, hnd⟩ := by
              simp only [sN, dif_pos k.isLt]; congr 1; exact Fin.ext hnk.symm
            rw [e2]; ring
          · rw [if_neg hc, if_pos (by omega)]
            have e3 : sN n = ς ⟨n, hnd⟩ := by simp only [sN, dif_pos hnd]
            rw [e3]; ring
        · rw [if_neg ha, if_neg hb]
          by_cases hc : n = s.val
          · have hns : (⟨n, hnd⟩ : Fin d) = s := Fin.ext hc
            rw [hns]
            by_cases hd' : n ≤ k.val
            · rw [if_pos hd']
              have hsk : s = k := Fin.ext (by omega)
              have e2 : sN k.val = ς s := by simp only [sN, dif_pos k.isLt]; rw [hsk]
              rw [e2]; ring
            · rw [if_neg hd', if_pos (by omega)]
              have e3 : sN n = ς s := by simp only [sN, dif_pos hnd]; rw [hns]
              rw [e3]; ring
          · have hl : lam ⟨n, hnd⟩ = ς ⟨n, hnd⟩ := hafter _ (show s.val < n by omega)
            rw [if_neg (by omega), if_neg (by omega), hl]; ring
  have := key d le_rfl
  rw [hsum, if_neg (by have := k.isLt; omega), if_neg (by have := s.isLt; omega)] at this
  have e : sN k.val = ς k := by simp only [sN, dif_pos k.isLt]
  rw [e] at this
  linarith

lemma terminal_ge (ς : YD d) (hς : IsYD ς) (k : Fin d) (m : ℕ) : k ≤ terminalRow ς k m := by
  unfold terminalRow
  split_ifs with hne
  · apply Finset.le_min'
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_contra hlt
    push Not at hlt
    have hc1 : c.val + 1 < d := by have := k.isLt; have : c.val < k.val := hlt; omega
    have := hc hc1
    have hmono : ς k ≤ ς (nextRow c hc1) := hς (show nextRow c hc1 ≤ k from by
      show c.val + 1 ≤ k.val; have : c.val < k.val := hlt; omega)
    omega
  · exact le_refl k

lemma char_mu (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hlam : IsValidEnv ς lam m) (k s : Fin d)
    (hks : k ≤ s) (hk : ∀ l, l < k → lam l = ς l)
    (hsC : ∀ h : s.val + 1 < d, ς (nextRow s h) < lam s)
    (hsmin : ∀ i, k ≤ i → i < s → ¬ (∀ h : i.val + 1 < d, ς (nextRow i h) < lam i))
    (hafter : ∀ i, s < i → lam i = ς i) : lam = overhangRemoval ς k m := by
  have h1 : ∀ i (hi : i.val + 1 < d), k ≤ i → i < s → lam i = ς (nextRow i hi) := by
    intro i hi hki his
    have := hsmin i hki his
    simp only [not_forall, not_lt] at this
    obtain ⟨h, hle⟩ := this
    have := hlam.2.1 i h
    exact le_antisymm hle this
  have hs : lam s = ς k - m := tele_sum ς lam m hlam k s hks hk h1 hafter
  have hcand : IsTerminalCandidate ς k m s := by
    intro h; have := hsC h; rw [hs] at this; linarith
  have hT : terminalRow ς k m = s := by
    unfold terminalRow
    have hne : (Finset.univ.filter (IsTerminalCandidate ς k m)).Nonempty :=
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcand⟩⟩
    rw [dif_pos hne]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcand⟩)
    · apply Finset.le_min'
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      by_contra hlt
      push Not at hlt
      have hc1 : c.val + 1 < d := by have := s.isLt; have : c.val < s.val := hlt; omega
      have h2 := hc hc1
      have hmono : ς s ≤ ς (nextRow c hc1) := hς (show nextRow c hc1 ≤ s from by
        show c.val + 1 ≤ s.val; have : c.val < s.val := hlt; omega)
      have h3 : lam s ≤ ς s := hlam.1 s
      rw [hs] at h3
      omega
  funext i
  unfold overhangRemoval
  rw [hT]
  by_cases hik : i < k
  · rw [if_pos hik]; exact hk i hik
  · rw [if_neg hik]
    by_cases his : i < s
    · rw [if_pos his]
      have hi1 : i.val + 1 < d := by have := s.isLt; have : i.val < s.val := his; omega
      rw [dif_pos hi1]
      exact h1 i hi1 (not_lt.mp hik) his
    · rw [if_neg his]
      by_cases hes : i = s
      · rw [if_pos hes, hes, hs]
      · rw [if_neg hes]
        exact hafter i (lt_of_le_of_ne (not_lt.mp his) (Ne.symm hes))

/-! ## Measure for the descent -/

def Aq (ς lam : YD d) (k : Fin d) : ℤ := ∑ i, (if i < k then (1 : ℤ) else 0) * (ς i - lam i)
def Bq (ς lam : YD d) : ℤ := ∑ i : Fin d, (i.val : ℤ) * (ς i - lam i)
def meas (ς lam : YD d) (k : Fin d) (m : ℕ) : ℤ := Aq ς lam k * ((d : ℤ) * m + 1) + Bq ς lam

lemma sum_move (ς lam : YD d) (f : Fin d → ℤ) (s t : Fin d) :
    ∑ i, f i * (ς i - (lam - unitVec s + unitVec t) i) = ∑ i, f i * (ς i - lam i) + f s - f t := by
  have : ∀ i, f i * (ς i - (lam - unitVec s + unitVec t) i) =
      f i * (ς i - lam i) + f i * unitVec s i - f i * unitVec t i := by
    intro i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [unitVec]

lemma Aq_nonneg (ς lam : YD d) (k : Fin d) (m : ℕ) (hlam : IsValidEnv ς lam m) : 0 ≤ Aq ς lam k := by
  unfold Aq
  apply Finset.sum_nonneg; intro i _
  have := hlam.1 i
  split_ifs <;> nlinarith

lemma Bq_nonneg (ς lam : YD d) (m : ℕ) (hlam : IsValidEnv ς lam m) : 0 ≤ Bq ς lam := by
  unfold Bq
  apply Finset.sum_nonneg; intro i _
  have := hlam.1 i
  have : (0 : ℤ) ≤ (i.val : ℤ) := by positivity
  nlinarith

lemma Bq_le (ς lam : YD d) (m : ℕ) (hlam : IsValidEnv ς lam m) : Bq ς lam ≤ (d : ℤ) * m := by
  unfold Bq
  calc ∑ i : Fin d, (i.val : ℤ) * (ς i - lam i) ≤ ∑ i, (d : ℤ) * (ς i - lam i) := by
        apply Finset.sum_le_sum; intro i _
        have h1 := hlam.1 i
        have h2 : (i.val : ℤ) ≤ (d : ℤ) := by have := i.isLt; omega
        nlinarith
    _ = (d : ℤ) * m := by rw [← Finset.mul_sum, hlam.2.2]

lemma meas_nonneg (ς lam : YD d) (k : Fin d) (m : ℕ) (hlam : IsValidEnv ς lam m) :
    0 ≤ meas ς lam k m := by
  unfold meas
  have := Aq_nonneg ς lam k m hlam
  have := Bq_nonneg ς lam m hlam
  have : (0 : ℤ) ≤ (d : ℤ) * m + 1 := by positivity
  nlinarith

/-! ## One descent step -/

def Dom (ς : YD d) (m : ℕ) (k : Fin d) (lam lam' : YD d) : Prop :=
  ∀ j : Fin d, k ≤ j → ∑ i ∈ Finset.Icc k j, fSymbol ς lam m i ^ 2 ≤
    ∑ i ∈ Finset.Icc k j, fSymbol ς lam' m i ^ 2

lemma zero_sq_le (x : ℝ) : (0 : ℝ) ^ 2 ≤ x ^ 2 := by simp; positivity

lemma step (ς : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m) (k : Fin d) (lam : YD d)
    (hlam : IsValidEnv ς lam m) (hne : lam ≠ overhangRemoval ς k m) :
    ∃ lam', IsValidEnv ς lam' m ∧ Dom ς m k lam lam' ∧
      (fSymbol ς lam m k < fSymbol ς lam' m k ∨
        (fSymbol ς lam m k = 0 ∧ fSymbol ς lam' m k = 0)) ∧
      meas ς lam' k m < meas ς lam k m := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  by_cases hI : ∃ l, l < k ∧ lam l < ς l
  · obtain ⟨l, hlk, hll⟩ := hI
    let s : Fin d := ⟨d - 1, by omega⟩
    have hsv : s.val = d - 1 := rfl
    have hks : k ≤ s := by show k.val ≤ s.val; rw [hsv]; have := k.isLt; omega
    have hst : s ≠ l := by
      intro h
      have h1 : s.val = l.val := by rw [h]
      have : l.val < k.val := hlk
      have := k.isLt
      omega
    have hsC : ∀ h : s.val + 1 < d, ς (nextRow s h) < lam s := by
      intro h; exfalso; rw [hsv] at h; omega
    have hv' := move_valid ς lam m hlam s l hst hsC hll
    refine ⟨lam - unitVec s + unitVec l, hv', ?_, ?_, ?_⟩
    · intro j _
      apply Finset.sum_le_sum; intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hc : (i ≤ s ∧ l < i) ∨ (i ≤ s ∧ s < l) ∨ (s < l ∧ l < i) :=
        Or.inl ⟨by show i.val ≤ s.val; rw [hsv]; have := i.isLt; omega,
          lt_of_lt_of_le hlk hi'.1⟩
      exact pow_le_pow_left₀ (fSymbol_nonneg _ _ _ _)
        (move_ge ς lam hς m hm hlam i s l hst hsC hll hc).1 2
    · have hc : (k ≤ s ∧ l < k) ∨ (k ≤ s ∧ s < l) ∨ (s < l ∧ l < k) := Or.inl ⟨hks, hlk⟩
      exact (move_ge ς lam hς m hm hlam k s l hst hsC hll hc).2
    · have hA : Aq ς (lam - unitVec s + unitVec l) k = Aq ς lam k - 1 := by
        unfold Aq; rw [sum_move, if_neg (not_lt.mpr hks), if_pos hlk]; ring
      have hB := Bq_le ς _ m hv'
      have hB0 := Bq_nonneg ς lam m hlam
      unfold meas; rw [hA]
      have : (0 : ℤ) ≤ (d : ℤ) * m := by positivity
      nlinarith
  · push Not at hI
    have hk : ∀ l, l < k → lam l = ς l := fun l hl => le_antisymm (hlam.1 l) (hI l hl)
    let Sset := Finset.univ.filter
      (fun i : Fin d => k ≤ i ∧ ∀ h : i.val + 1 < d, ς (nextRow i h) < lam i)
    have hSne : Sset.Nonempty := by
      refine ⟨⟨d - 1, by omega⟩, ?_⟩
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by show k.val ≤ d - 1; have := k.isLt; omega, fun h => ?_⟩
      exfalso; omega
    have hsmem := Finset.min'_mem Sset hSne
    simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hsmem
    obtain ⟨hks, hsC⟩ := hsmem
    have hsmin : ∀ i, k ≤ i → i < Sset.min' hSne →
        ¬ (∀ h : i.val + 1 < d, ς (nextRow i h) < lam i) := by
      intro i hki his hC
      have : Sset.min' hSne ≤ i := Finset.min'_le Sset i (by
        simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hki, hC⟩)
      exact absurd his (not_lt.mpr this)
    let Tset := Finset.univ.filter (fun i : Fin d => k ≤ i ∧ lam i < ς i)
    have hTne : Tset.Nonempty := by
      by_contra hT
      rw [Finset.not_nonempty_iff_eq_empty] at hT
      have hall : ∀ i, lam i = ς i := by
        intro i
        by_cases hik : i < k
        · exact hk i hik
        · by_contra hneq
          have hlt : lam i < ς i := lt_of_le_of_ne (hlam.1 i) hneq
          have hmem : i ∈ Tset := by
            simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨not_lt.mp hik, hlt⟩
          rw [hT] at hmem; exact absurd hmem (Finset.notMem_empty i)
      have h3 := hlam.2.2
      simp only [hall, sub_self, Finset.sum_const_zero] at h3
      omega
    have htmem := Finset.max'_mem Tset hTne
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at htmem
    obtain ⟨hkt, htl⟩ := htmem
    have hafter_t : ∀ i, Tset.max' hTne < i → lam i = ς i := by
      intro i hti
      by_contra hneq
      have hlt : lam i < ς i := lt_of_le_of_ne (hlam.1 i) hneq
      have : i ≤ Tset.max' hTne := Finset.le_max' Tset i (by
        simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨le_trans hkt (le_of_lt hti), hlt⟩)
      exact absurd hti (not_lt.mpr this)
    set s := Sset.min' hSne with hs_def
    set t := Tset.max' hTne with ht_def
    by_cases hts : t ≤ s
    · exfalso; apply hne
      exact char_mu ς lam hς m hlam k s hks hk hsC hsmin
        (fun i hi => hafter_t i (lt_of_le_of_lt hts hi))
    · push Not at hts
      have hst : s ≠ t := ne_of_lt hts
      have hv' := move_valid ς lam m hlam s t hst hsC htl
      refine ⟨lam - unitVec s + unitVec t, hv', ?_, ?_, ?_⟩
      · intro j hj
        by_cases hjs : j ≤ s
        · apply Finset.sum_le_sum; intro i hi
          have hi' := Finset.mem_Icc.mp hi
          have hc : (i ≤ s ∧ t < i) ∨ (i ≤ s ∧ s < t) ∨ (s < t ∧ t < i) :=
            Or.inr (Or.inl ⟨le_trans hi'.2 hjs, hts⟩)
          exact pow_le_pow_left₀ (fSymbol_nonneg _ _ _ _)
            (move_ge ς lam hς m hm hlam i s t hst hsC htl hc).1 2
        · push Not at hjs
          have h1 := sum_fsq ς lam hς m hm hlam hd
          have h2 := sum_fsq ς _ hς m hm hv' hd
          rw [← Finset.sum_add_sum_compl (Finset.Icc k j)] at h1
          rw [← Finset.sum_add_sum_compl (Finset.Icc k j)] at h2
          have hcomp : ∑ i ∈ (Finset.Icc k j)ᶜ, fSymbol ς (lam - unitVec s + unitVec t) m i ^ 2 ≤
              ∑ i ∈ (Finset.Icc k j)ᶜ, fSymbol ς lam m i ^ 2 := by
            apply Finset.sum_le_sum; intro i hi
            rw [Finset.mem_compl, Finset.mem_Icc] at hi
            by_cases hik : i < k
            · have his : i ≠ s := ne_of_lt (lt_of_lt_of_le hik hks)
              have hit : i ≠ t := ne_of_lt (lt_of_lt_of_le hik hkt)
              rw [fSymbol_zero ς _ m i (by rw [move_apply_ne lam s t i his hit]; exact hk i hik)]
              exact zero_sq_le _
            · have hji : j < i := by
                by_contra hh; push Not at hh; exact hi ⟨not_lt.mp hik, hh⟩
              by_cases hit : i ≤ t
              · have hc : (s < i ∧ i ≤ t) ∨ (s < i ∧ t < s) ∨ (t < s ∧ i ≤ t) :=
                  Or.inl ⟨lt_trans hjs hji, hit⟩
                exact pow_le_pow_left₀ (fSymbol_nonneg _ _ _ _)
                  (move_le ς lam hς m hm hlam i s t hst hsC htl hc) 2
              · push Not at hit
                have his : i ≠ s := ne_of_gt (lt_trans hts hit)
                have hit' : i ≠ t := ne_of_gt hit
                rw [fSymbol_zero ς _ m i (by rw [move_apply_ne lam s t i his hit']; exact hafter_t i hit)]
                exact zero_sq_le _
          linarith
      · have hc : (k ≤ s ∧ t < k) ∨ (k ≤ s ∧ s < t) ∨ (s < t ∧ t < k) :=
          Or.inr (Or.inl ⟨hks, hts⟩)
        exact (move_ge ς lam hς m hm hlam k s t hst hsC htl hc).2
      · have hA : Aq ς (lam - unitVec s + unitVec t) k = Aq ς lam k := by
          unfold Aq; rw [sum_move, if_neg (not_lt.mpr hks), if_neg (not_lt.mpr hkt)]; ring
        have hB : Bq ς (lam - unitVec s + unitVec t) = Bq ς lam + s.val - t.val := by
          unfold Bq; rw [sum_move]
        unfold meas; rw [hA, hB]
        have : (s.val : ℤ) < t.val := by exact_mod_cast hts
        linarith

/-! ## The induction -/

lemma mu_k_lt (ς : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m) (k : Fin d)
    (hgap : ∀ h : k.val + 1 < d, 1 ≤ ς k - ς (nextRow k h)) :
    overhangRemoval ς k m k < ς k := by
  unfold overhangRemoval
  rw [if_neg (lt_irrefl k)]
  have hT := terminal_ge ς hς k m
  by_cases hkT : k < terminalRow ς k m
  · rw [if_pos hkT]
    have hk1 : k.val + 1 < d := by
      have := (terminalRow ς k m).isLt; have : k.val < (terminalRow ς k m).val := hkT; omega
    rw [dif_pos hk1]
    have := hgap hk1; omega
  · rw [if_neg hkT]
    have heq : k = terminalRow ς k m := le_antisymm hT (not_lt.mp hkT)
    rw [if_pos heq]
    omega

lemma F_mu_pos (ς : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m) (k : Fin d)
    (hgap : ∀ h : k.val + 1 < d, 1 ≤ ς k - ς (nextRow k h))
    (hval : IsValidEnv ς (overhangRemoval ς k m) m) :
    0 < fSymbol ς (overhangRemoval ς k m) m k := by
  unfold fSymbol
  have hrem : RemovableAt ς k := fun h => by have := hgap h; omega
  rw [if_pos hrem]
  exact Real.sqrt_pos.mpr (formula_pos ς _ hς m hm hval k (mu_k_lt ς hς m hm k hgap))

theorem main_dom (ς : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m) (k : Fin d)
    (hgap : ∀ h : k.val + 1 < d, 1 ≤ ς k - ς (nextRow k h)) :
    ∀ (N : ℕ) (lam : YD d), IsValidEnv ς lam m → (meas ς lam k m).toNat ≤ N →
      lam ≠ overhangRemoval ς k m →
      Dom ς m k lam (overhangRemoval ς k m) ∧
        fSymbol ς lam m k ^ 2 < fSymbol ς (overhangRemoval ς k m) m k ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro lam hlam hN hne
    obtain ⟨lam', hv', hdom, hstr, hmeas⟩ := step ς hς m hm k lam hlam hne
    by_cases heq : lam' = overhangRemoval ς k m
    · rw [heq] at hdom hstr hv'
      refine ⟨hdom, ?_⟩
      have hpos := F_mu_pos ς hς m hm k hgap hv'
      rcases hstr with h | ⟨_, h0⟩
      · exact pow_lt_pow_left₀ h (fSymbol_nonneg _ _ _ _) two_ne_zero
      · rw [h0] at hpos; exact absurd hpos (lt_irrefl 0)
    · have h0 := meas_nonneg ς lam' k m hv'
      have hpos : 0 < meas ς lam k m := lt_of_le_of_lt h0 hmeas
      have hlt : (meas ς lam' k m).toNat < N :=
        lt_of_lt_of_le ((Int.toNat_lt_toNat hpos).mpr hmeas) hN
      obtain ⟨hdom', hstr'⟩ := ih _ hlt lam' hv' le_rfl heq
      refine ⟨fun j hj => le_trans (hdom j hj) (hdom' j hj), ?_⟩
      have hk := hdom k le_rfl
      simp only [Finset.Icc_self, Finset.sum_singleton] at hk
      linarith

end W45b

theorem solution {d : ℕ} (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m)
    (hlam : IsValidEnv ς lam m) (k : Fin d)
    (hgap : ∀ h : k.val + 1 < d, 1 ≤ ς k - ς (nextRow k h))
    (hne : lam ≠ overhangRemoval ς k m) :
    (∀ j : Fin d, k ≤ j →
      ∑ i ∈ Finset.Icc k j, fSymbol ς lam m i ^ 2 ≤
        ∑ i ∈ Finset.Icc k j, fSymbol ς (overhangRemoval ς k m) m i ^ 2) ∧
    fSymbol ς lam m k ^ 2 < fSymbol ς (overhangRemoval ς k m) m k ^ 2 :=
  W45b.main_dom ς hς m hm k hgap _ lam hlam le_rfl hne
