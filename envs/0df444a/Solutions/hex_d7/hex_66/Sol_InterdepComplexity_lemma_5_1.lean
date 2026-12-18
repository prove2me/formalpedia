-- Prove2me | solution 1 for InterdepComplexity.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:14:51.966787+00:00
-- url     : https://prove2.me/submissions/83893f5c-48be-47af-a669-8b508eb2bdd0

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses

set_option autoImplicit false

namespace InterdepComplexity.L51
open Finset

variable {n k : ℕ}

/-- the level `ℓ = ‖s‖₁` of a profile (0-based signals) -/
def lev (s : Profile n k) : ℕ := ∑ j, (s j).val

/-- `b_ℓ = a_ℓ + 1` with `a_ℓ = ℓ (2nk − ℓ)` -/
def bL (n k : ℕ) (ℓ : ℝ) : ℝ := ℓ * (2 * ((n * k : ℕ) : ℝ) - ℓ) + 1

/-- the value table of Lemma 5.1 -/
def vT (ρ : Fin n → Profile n k → ℝ) : Fin n → Profile n k → ℝ :=
  fun i s => ρ i s * bL n k (lev s)

theorem lev_update (s : Profile n k) (j : Fin n) (t : Fin k) :
    lev (Function.update s j t) = (∑ l ∈ univ.erase j, (s l).val) + t.val := by
  unfold lev
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

theorem lev_le (s : Profile n k) : lev s + n ≤ n * k := by
  unfold lev
  have : ∑ j : Fin n, ((s j).val + 1) ≤ ∑ _j : Fin n, k :=
    Finset.sum_le_sum fun j _ => (s j).isLt
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at this
  linarith [Nat.mul_comm n k]

theorem bL_le (ℓ : ℝ) : bL n k ℓ ≤ ((n * k : ℕ) : ℝ) ^ 2 + 1 := by
  unfold bL; nlinarith [sq_nonneg (((n * k : ℕ) : ℝ) - ℓ)]

theorem bL_pos (ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ ((n * k : ℕ) : ℝ)) : 0 < bL n k ℓ := by
  unfold bL; nlinarith

theorem bL_sub (A B : ℝ) : bL n k B - bL n k A = (B - A) * (2 * ((n * k : ℕ) : ℝ) - A - B) := by
  unfold bL; ring

theorem lev_real_le (s : Profile n k) : (lev s : ℝ) + n ≤ ((n * k : ℕ) : ℝ) := by
  exact_mod_cast lev_le s

theorem rest_eq {s s' : Profile n k} {j : Fin n} (hss : ∀ l, l ≠ j → s l ≤ s' l)
    (h : ∑ l ∈ univ.erase j, (s' l).val ≤ ∑ l ∈ univ.erase j, (s l).val) (u : Fin k) :
    Function.update s j u = Function.update s' j u := by
  have hle : ∀ l ∈ univ.erase j, (s l).val ≤ (s' l).val :=
    fun l hl => hss l (Finset.ne_of_mem_erase hl)
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1
    (le_antisymm (Finset.sum_le_sum hle) h)
  funext l
  by_cases hl : l = j
  · subst hl; simp
  · rw [Function.update_of_ne hl, Function.update_of_ne hl]
    exact Fin.ext (heq l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩))

section
variable (ρ : Fin n → Profile n k → ℝ) (hρ : IsRatioCollection ρ)
  (hr : ∀ i s, 1 - 1 / (((n * k : ℕ) : ℝ) ^ 2 + 1) ≤ ρ i s)
include hρ hr

theorem vT_pos (i : Fin n) (s : Profile n k) : 0 < vT ρ i s := by
  have := lev_real_le s
  exact mul_pos (hρ.1 i s).1 (bL_pos _ (by positivity) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]))

/-- the key comparison: a strictly higher level gives a strictly larger value -/
theorem vT_lt (i j : Fin n) (s s' : Profile n k) (h : lev s < lev s') : vT ρ i s < vT ρ j s' := by
  set L : ℝ := ((n * k : ℕ) : ℝ)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have hA := lev_real_le s
  have hB := lev_real_le s'
  have hAB : (lev s : ℝ) + 1 ≤ lev s' := by exact_mod_cast h
  have hL : 0 < L ^ 2 + 1 := by positivity
  have hbA := bL_pos (n := n) (k := k) (lev s) (by positivity) (by linarith)
  have hbB := bL_pos (n := n) (k := k) (lev s') (by positivity) (by linarith)
  have hbBle := bL_le (n := n) (k := k) (lev s')
  have hdiff := bL_sub (n := n) (k := k) (lev s) (lev s')
  have hd : 3 ≤ bL n k (lev s') - bL n k (lev s) := by
    rw [hdiff]; nlinarith
  have hρi := (hρ.1 i s).2
  have hρj := hr j s'
  have e1 : 1 / (L ^ 2 + 1) * bL n k (lev s') ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hL]; exact hbBle
  unfold vT
  calc ρ i s * bL n k (lev s) ≤ bL n k (lev s) := by nlinarith
    _ < (1 - 1 / (L ^ 2 + 1)) * bL n k (lev s') := by nlinarith
    _ ≤ ρ j s' * bL n k (lev s') := by nlinarith

theorem iSup_vT (s : Profile n k) : (⨆ j, vT ρ j s) = bL n k (lev s) := by
  obtain ⟨i0, hi0⟩ := hρ.2 s
  have hb := (vT_pos ρ hρ hr i0 s)
  have hbpos : 0 < bL n k (lev s) := by
    unfold vT at hb; rw [hi0, one_mul] at hb; exact hb
  have : Nonempty (Fin n) := ⟨i0⟩
  apply le_antisymm
  · apply ciSup_le; intro j
    unfold vT; have := (hρ.1 j s).2; nlinarith
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove i0 (by unfold vT; rw [hi0, one_mul])

theorem iInf_inv_vT (s : Profile n k) : (⨅ j, 1 / vT ρ j s) = 1 / bL n k (lev s) := by
  obtain ⟨i0, hi0⟩ := hρ.2 s
  have hb := (vT_pos ρ hρ hr i0 s)
  have hbpos : 0 < bL n k (lev s) := by
    unfold vT at hb; rw [hi0, one_mul] at hb; exact hb
  have : Nonempty (Fin n) := ⟨i0⟩
  apply le_antisymm
  · exact ciInf_le_of_le (Set.finite_range _).bddBelow i0 (by unfold vT; rw [hi0, one_mul])
  · apply le_ciInf; intro j
    have hv := vT_pos ρ hρ hr j s
    apply one_div_le_one_div_of_le hv
    unfold vT; have := (hρ.1 j s).2; nlinarith

theorem vT_bounds (i : Fin n) (s : Profile n k) :
    vT ρ i s ≤ bL n k (lev s) ∧ (1 - 1 / (((n * k : ℕ) : ℝ) ^ 2 + 1)) * bL n k (lev s) ≤ vT ρ i s ∧
      1 / (((n * k : ℕ) : ℝ) ^ 2 + 1) * bL n k (lev s) ≤ 1 := by
  have hA := lev_real_le s
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb := bL_pos (n := n) (k := k) (lev s) (by positivity) (by linarith)
  have hL : 0 < ((n * k : ℕ) : ℝ) ^ 2 + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold vT; have := (hρ.1 i s).2; nlinarith
  · unfold vT; have := hr i s; nlinarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_one hL]; exact bL_le _

theorem vT_mono_other (i : Fin n) {s s' : Profile n k} {j : Fin n} (hss : ∀ l, l ≠ j → s l ≤ s' l)
    (u : Fin k) : vT ρ i (Function.update s j u) ≤ vT ρ i (Function.update s' j u) := by
  by_cases h : ∑ l ∈ univ.erase j, (s' l).val ≤ ∑ l ∈ univ.erase j, (s l).val
  · rw [rest_eq hss h u]
  · apply le_of_lt; apply vT_lt ρ hρ hr
    rw [lev_update, lev_update]; omega

theorem vT_strict (i j : Fin n) (s : Profile n k) (t t' : Fin k) (h : t < t') :
    vT ρ i (Function.update s j t) < vT ρ i (Function.update s j t') := by
  apply vT_lt ρ hρ hr
  rw [lev_update, lev_update]; exact Nat.add_lt_add_left h _

theorem vT_sos : IsSOSValues (vT ρ) := by
  intro i j t t' htt s s' hss
  rcases eq_or_lt_of_le htt with h | h
  · subst h; simp
  by_cases hP : ∑ l ∈ univ.erase j, (s' l).val ≤ ∑ l ∈ univ.erase j, (s l).val
  · rw [rest_eq hss hP t, rest_eq hss hP t']
  push Not at hP
  have e1 := lev_update s j t
  have e2 := lev_update s j t'
  have e3 := lev_update s' j t
  have e4 := lev_update s' j t'
  generalize ∑ l ∈ univ.erase j, (s l).val = P at e1 e2 hP
  generalize ∑ l ∈ univ.erase j, (s' l).val = P' at e3 e4 hP
  obtain ⟨u1, -, w1⟩ := vT_bounds ρ hρ hr i (Function.update s j t)
  obtain ⟨-, l2, w2⟩ := vT_bounds ρ hρ hr i (Function.update s j t')
  obtain ⟨-, l3, w3⟩ := vT_bounds ρ hρ hr i (Function.update s' j t)
  obtain ⟨u4, -, -⟩ := vT_bounds ρ hρ hr i (Function.update s' j t')
  have hd1 := bL_sub (n := n) (k := k) (lev (Function.update s j t)) (lev (Function.update s j t'))
  have hd2 := bL_sub (n := n) (k := k) (lev (Function.update s' j t)) (lev (Function.update s' j t'))
  rw [e1, e2] at hd1
  rw [e3, e4] at hd2
  rw [e1] at u1 w1
  rw [e2] at l2 w2
  rw [e3] at l3 w3
  rw [e4] at u4
  push_cast at hd1 hd2 u1 w1 l2 w2 l3 w3 u4
  have hPP : (P : ℝ) + 1 ≤ P' := by exact_mod_cast hP
  have htt' : (t.val : ℝ) + 1 ≤ t'.val := by exact_mod_cast h
  have key : 2 ≤ (bL n k (P + t'.val) - bL n k (P + t.val)) -
      (bL n k (P' + t'.val) - bL n k (P' + t.val)) := by
    rw [hd1, hd2]; nlinarith
  nlinarith

theorem sos_cost : IsSOSCosts (fun i s => 1 / vT ρ i s) := by
  intro i j t t' htt s s' hss
  have hx := vT_pos ρ hρ hr i (Function.update s j t)
  have hy := vT_pos ρ hρ hr i (Function.update s j t')
  have hx' := vT_pos ρ hρ hr i (Function.update s' j t)
  have hy' := vT_pos ρ hρ hr i (Function.update s' j t')
  have hxx' := vT_mono_other ρ hρ hr i hss t
  have hyy' := vT_mono_other ρ hρ hr i hss t'
  have hxy : vT ρ i (Function.update s j t) ≤ vT ρ i (Function.update s j t') := by
    rcases eq_or_lt_of_le htt with h | h
    · rw [h]
    · exact (vT_strict ρ hρ hr i j s t t' h).le
  have hxy2 : vT ρ i (Function.update s' j t) ≤ vT ρ i (Function.update s' j t') := by
    rcases eq_or_lt_of_le htt with h | h
    · rw [h]
    · exact (vT_strict ρ hρ hr i j s' t t' h).le
  have hsos := vT_sos ρ hρ hr i j t t' htt s s' hss
  set x := vT ρ i (Function.update s j t)
  set y := vT ρ i (Function.update s j t')
  set x' := vT ρ i (Function.update s' j t)
  set y' := vT ρ i (Function.update s' j t')
  rw [div_sub_div _ _ hx'.ne' hy'.ne', div_sub_div _ _ hx.ne' hy.ne']
  simp only [one_mul, mul_one]
  have h1 : 0 ≤ y' - x' := by nlinarith
  calc (y' - x') / (x' * y') ≤ (y - x) / (x' * y') :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (y - x) / (x * y) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (mul_le_mul hxx' hyy' hy.le hx'.le)

end

end InterdepComplexity.L51

open InterdepComplexity InterdepComplexity.L51 in
theorem solution {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : IsRatioCollection ρ)
    (hr : ∀ i s, 1 - 1 / (((n * k : ℕ) : ℝ) ^ 2 + 1) ≤ ρ i s) :
    (∃ v : Fin n → Profile n k → ℝ, (∀ i s, 0 < v i s) ∧ IsStrictlyIncreasing v ∧ IsSOSValues v ∧
      valueRatios v = ρ) ∧
    (∃ c : Fin n → Profile n k → ℝ, (∀ i s, 0 < c i s) ∧ IsStrictlyDecreasing c ∧ IsSOSCosts c ∧
      costRatios c = ρ) := by
  refine ⟨⟨vT ρ, vT_pos ρ hρ hr, fun i j s t t' h => vT_strict ρ hρ hr i j s t t' h,
    vT_sos ρ hρ hr, ?_⟩, ⟨fun i s => 1 / vT ρ i s, fun i s => by
      have := vT_pos ρ hρ hr i s; positivity,
    fun i j s t t' h => one_div_lt_one_div_of_lt (vT_pos ρ hρ hr _ _) (vT_strict ρ hρ hr i j s t t' h),
    sos_cost ρ hρ hr, ?_⟩⟩
  · funext i s
    unfold valueRatios
    rw [iSup_vT ρ hρ hr]
    have hb : 0 < bL n k (lev s) := by
      obtain ⟨i0, hi0⟩ := hρ.2 s
      have := vT_pos ρ hρ hr i0 s; unfold vT at this; rwa [hi0, one_mul] at this
    unfold vT; field_simp
  · funext i s
    unfold costRatios
    rw [iInf_inv_vT ρ hρ hr]
    have hb : 0 < bL n k (lev s) := by
      obtain ⟨i0, hi0⟩ := hρ.2 s
      have := vT_pos ρ hρ hr i0 s; unfold vT at this; rwa [hi0, one_mul] at this
    have hρ0 := (hρ.1 i s).1
    unfold vT; field_simp
