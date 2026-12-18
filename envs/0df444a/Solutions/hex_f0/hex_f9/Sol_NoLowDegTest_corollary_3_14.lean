-- Prove2me | solution 1 for NoLowDegTest.corollary_3_14
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:02:09.649982+00:00
-- url     : https://prove2.me/submissions/4788cbcd-e48c-4ba6-95bd-0e0821ad91f1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount
import Theorems.hex_1c.hex_48.Thm_NoLowDegTest_theorem_1_6

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace C314

lemma errorProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (q t : ℕ) (y : ι → ZMod q) :
    0 ≤ errorProb q t y := by
  unfold errorProb; positivity

lemma map_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] (t : ℕ)
    (V : Submodule (ZMod q) (ι → ZMod q)) (S : Finset (Fin t → ι))
    (huniq : ∀ a ∈ S, ∀ a' ∈ S, ((errVec a : ι → ZMod q) - errVec a') ∈ V →
      (errVec a : ι → ZMod q) = errVec a') :
    (S.card : ℝ) / (Fintype.card ι : ℝ) ^ t ≤ pDecode t V := by
  classical
  set Y : Finset (ι → ZMod q) := S.image (fun a => (errVec a : ι → ZMod q)) with hY
  have hVpos : (0 : ℝ) < (Nat.card V : ℝ) := by
    have : 0 < Nat.card V := Nat.card_pos
    exact_mod_cast this
  have h1 : ∀ x : ι → ZMod q, ∑ y ∈ Y.filter (fun y => y - x ∈ V), errorProb q t y ≤
      ⨆ v : V, errorProb q t (x + (v : ι → ZMod q)) := by
    intro x
    have hbdd : BddAbove (Set.range fun v : V => errorProb q t (x + (v : ι → ZMod q))) :=
      (Set.finite_range _).bddAbove
    have hcard : ∀ y1 ∈ Y.filter (fun y => y - x ∈ V), ∀ y2 ∈ Y.filter (fun y => y - x ∈ V),
        y1 = y2 := by
      intro y1 hy1 y2 hy2
      simp only [Finset.mem_filter, hY, Finset.mem_image] at hy1 hy2
      obtain ⟨⟨a1, ha1, rfl⟩, hv1⟩ := hy1
      obtain ⟨⟨a2, ha2, rfl⟩, hv2⟩ := hy2
      apply huniq a1 ha1 a2 ha2
      have := V.sub_mem hv1 hv2
      simpa using this
    by_cases hne : (Y.filter (fun y => y - x ∈ V)).Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hs : Y.filter (fun y => y - x ∈ V) = {y} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hy, fun z hz => hcard z hz y hy⟩
      rw [hs, Finset.sum_singleton]
      have hyx : y - x ∈ V := (Finset.mem_filter.1 hy).2
      calc errorProb q t y = errorProb q t (x + ((⟨y - x, hyx⟩ : V) : ι → ZMod q)) := by simp
        _ ≤ ⨆ v : V, errorProb q t (x + (v : ι → ZMod q)) := le_ciSup hbdd ⟨y - x, hyx⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact le_ciSup_of_le hbdd 0 (errorProb_nonneg q t _)
  have hfib : ∀ y : ι → ZMod q, (Finset.univ.filter fun x : ι → ZMod q => y - x ∈ V).card =
      Nat.card V := by
    intro y
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    apply Fintype.card_congr
    exact { toFun := fun x => ⟨y - x.1, x.2⟩
            invFun := fun v => ⟨y - v.1, by simp⟩
            left_inv := fun x => by ext; simp
            right_inv := fun v => by ext; simp }
  have h2 : ∑ x : ι → ZMod q, ∑ y ∈ Y.filter (fun y => y - x ∈ V), errorProb q t y =
      (Nat.card V : ℝ) * ∑ y ∈ Y, errorProb q t y := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfib, mul_comm]
  have h3 : (S.card : ℝ) / (Fintype.card ι : ℝ) ^ t ≤ ∑ y ∈ Y, errorProb q t y := by
    unfold errorProb
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hfw := Finset.card_eq_sum_card_fiberwise (f := fun a : Fin t → ι => (errVec a : ι → ZMod q))
      (s := Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) ∈ Y) (t := Y)
      (fun a ha => (Finset.mem_filter.1 ha).2)
    have hfw2 : ∀ y ∈ Y, ((Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) ∈ Y).filter
        (fun a => (errVec a : ι → ZMod q) = y)).card =
        (Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) = y).card := by
      intro y hy
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hy, h⟩
    rw [Finset.sum_congr rfl hfw2] at hfw
    have hS : S.card ≤ (Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) ∈ Y).card := by
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hY, Finset.mem_image]
      exact ⟨a, ha, rfl⟩
    rw [hfw] at hS
    exact_mod_cast hS
  unfold pDecode
  rw [← Finset.sum_div]
  rw [le_div_iff₀ hVpos]
  calc (S.card : ℝ) / (Fintype.card ι : ℝ) ^ t * (Nat.card V : ℝ)
      ≤ (∑ y ∈ Y, errorProb q t y) * (Nat.card V : ℝ) := by
        apply mul_le_mul_of_nonneg_right h3 hVpos.le
    _ = ∑ x : ι → ZMod q, ∑ y ∈ Y.filter (fun y => y - x ∈ V), errorProb q t y := by
        rw [h2, mul_comm]
    _ ≤ ∑ x : ι → ZMod q, ⨆ v : V, errorProb q t (x + (v : ι → ZMod q)) :=
        Finset.sum_le_sum (fun x _ => h1 x)


lemma pDecode_zero_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (V : Submodule (ZMod q) (ι → ZMod q)) : 1 ≤ pDecode 0 V := by
  have h := map_bound (q := q) 0 V Finset.univ (fun a _ a' _ _ => by
    have : a = a' := Subsingleton.elim _ _
    rw [this])
  simpa using h

lemma sqrt_bound (p ε : ℝ) (hp : 1 - ε ≤ p) : Real.sqrt (1 - p ^ 2) ≤ Real.sqrt (2 * ε) := by
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (1 - p)]

end C314

/-- Corollary 3.14, arXiv:2608.00265v1, p. 16 (proved on p. 30): let `q` be prime, `m ≥ 1`,
`0 ≤ d ≤ ⌊(m(q−1)−2)/2⌋`, `0 ≤ r ≤ m`, `C = RM_q[m, 2d+1]`, `t ≤ D_{d,q}(r)` and
`e_t ∼ E^t_{q^m,q}`. Then `√(1 − p^t_decode(C^⊥)²) ≤ √(2tq^{r−m})`. -/
theorem solution {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m) (d r t : ℕ)
    (hd : 2 * d + 2 ≤ m * (q - 1)) (hr : r ≤ m) (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d) :
    Real.sqrt (1 - pDecode t (dualCode (RM q m ((2 * d + 1 : ℕ) : ℤ))) ^ 2) ≤
      Real.sqrt (2 * (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m)) := by
  rcases Nat.eq_zero_or_pos t with h0 | htpos
  · subst h0
    have h1 := C314.pDecode_zero_ge (q := q) (dualCode (RM q m ((2 * d + 1 : ℕ) : ℤ)))
    have h2 : 1 - pDecode 0 (dualCode (RM q m ((2 * d + 1 : ℕ) : ℤ))) ^ 2 ≤ 0 := by nlinarith
    rw [Real.sqrt_eq_zero'.2 h2]
    exact Real.sqrt_nonneg _
  · have h16 := theorem_1_6 d r t hr htpos ht
    have := C314.sqrt_bound _ _ h16
    rw [mul_assoc]
    exact this
