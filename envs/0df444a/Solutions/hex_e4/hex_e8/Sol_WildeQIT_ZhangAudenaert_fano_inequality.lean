-- Prove2me | solution 1 for WildeQIT.ZhangAudenaert.fano_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:44:41.81627+00:00
-- url     : https://prove2.me/submissions/1b4d5b26-c676-465f-9658-3c89182ed9e9

import Mathlib
import Definitions.hex_9e.hex_a1.Def_WildeQIT_entropy
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_7c.hex_ad.Def_WildeQIT_classicalTraceDist
import Definitions.hex_dd.hex_48.Def_WildeQIT_condEntropy
import Definitions.hex_04.hex_4f.Def_WildeQIT_ZhangAudenaert_probNe
import Definitions.hex_1f.hex_8c.Def_WildeQIT_IsMarkovChain

namespace WildeQIT.ZhangAudenaert.ZAaux

open Finset

lemma gibbs_log {ι : Type} (s : Finset ι) (c t : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (ht : ∀ i ∈ s, 0 ≤ t i) (hpos : ∀ i ∈ s, 0 < c i → 0 < t i) :
    ∑ i ∈ s, c i * Real.log (t i / c i) ≤ ∑ i ∈ s, t i - ∑ i ∈ s, c i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rcases (hc i hi).eq_or_lt with h | h
  · rw [← h]; simp [ht i hi]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos (hpos i hi h) h)
    calc c i * Real.log (t i / c i) ≤ c i * (t i / c i - 1) := mul_le_mul_of_nonneg_left h1 h.le
      _ = t i - c i := by field_simp

lemma probNe_eq_zero_of_card_le_one {α : Type} [Fintype α] [DecidableEq α] (c : FinDist (α × α))
    (h : Fintype.card α ≤ 1) : probNe c = 0 := by
  have hs : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 h
  unfold probNe
  apply Finset.sum_eq_zero
  intro t ht
  exact absurd (Subsingleton.elim _ _) (Finset.mem_filter.1 ht).2

lemma diag_add_probNe {α : Type} [Fintype α] [DecidableEq α] (c : FinDist (α × α)) :
    ∑ t ∈ univ.filter (fun t : α × α => t.1 = t.2), c.prob t + probNe c = 1 := by
  have := Finset.sum_filter_add_sum_filter_not univ (fun t : α × α => t.1 = t.2) c.prob
  rw [c.sum_eq_one] at this
  exact this

lemma sum_filter_diag {α : Type} [Fintype α] [DecidableEq α] (f : α × α → ℝ) :
    ∑ t ∈ univ.filter (fun t : α × α => t.1 = t.2), f t = ∑ x, f (x, x) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq]
  simp

lemma condEntropy_eq_log {α β : Type} [Fintype α] [Fintype β] (c : FinDist (α × β)) :
    condEntropy c = (-∑ t, c.prob t * Real.log (c.prob t / c.snd.prob t.2)) / Real.log 2 := by
  unfold condEntropy
  rw [Fintype.sum_prod_type, neg_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Real.logb]
  ring

/-- Fano-type bound `H(X|X̂) ≤ h₂(p_e) + p_e log(|α|-1)` for any pair `(X, X̂)`. -/
theorem fano_core {α : Type} [Fintype α] [DecidableEq α] (c : FinDist (α × α)) :
    condEntropy c ≤ binaryEntropy (probNe c) +
      probNe c * Real.logb 2 ((Fintype.card α : ℝ) - 1) := by
  set pe := probNe c with hpe
  set d : ℝ := (Fintype.card α : ℝ) - 1 with hd
  have hdiag := diag_add_probNe c
  rw [← hpe] at hdiag
  have hpe0 : 0 ≤ pe := Finset.sum_nonneg fun t _ => c.nonneg t
  let w : α × α → ℝ := fun t => if t.1 = t.2 then 1 - pe else pe / d
  let cY : α → ℝ := c.snd.prob
  have hcY : ∀ t : α × α, c.prob t ≤ cY t.2 := by
    intro t
    show c.prob t ≤ ∑ x, c.prob (x, t.2)
    have := Finset.single_le_sum (f := fun x => c.prob (x, t.2)) (fun x _ => c.nonneg (x, t.2))
      (Finset.mem_univ t.1)
    simpa using this
  -- sum of w over first coordinate is 1
  have hwsum : ∀ y : α, ∑ x, w (x, y) = 1 := by
    intro y
    rw [Fintype.sum_eq_add_sum_compl y]
    have h1 : ∑ x ∈ ({y} : Finset α)ᶜ, w (x, y) = ∑ x ∈ ({y} : Finset α)ᶜ, pe / d := by
      apply Finset.sum_congr rfl
      intro x hx
      have : x ≠ y := by simpa using hx
      simp [w, this]
    rw [h1, Finset.sum_const, Finset.card_compl, Finset.card_singleton]
    simp only [w, if_pos rfl, nsmul_eq_mul]
    rcases le_or_gt (Fintype.card α) 1 with hc | hc
    · have := probNe_eq_zero_of_card_le_one c hc
      rw [← hpe] at this
      rw [this]; simp
    · have hd1 : (1 : ℝ) ≤ d := by
        rw [hd]; have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hc
        linarith
      rw [Nat.cast_sub (by omega)]
      push_cast
      rw [← hd]
      field_simp
      ring
  let s : α × α → ℝ := fun t => w t * cY t.2
  have hssum : ∑ t, s t = 1 := by
    simp only [s]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hwsum, one_mul]
    exact c.snd.sum_eq_one
  have hw_nonneg : ∀ t, 0 ≤ w t := by
    intro t
    simp only [w]
    split_ifs
    · linarith [show 0 ≤ ∑ t ∈ univ.filter (fun t : α × α => t.1 = t.2), c.prob t from
        Finset.sum_nonneg fun t _ => c.nonneg t]
    · apply div_nonneg hpe0
      rw [hd]
      have : (1 : ℝ) ≤ Fintype.card α := by
        have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨t.1⟩
        exact_mod_cast this
      linarith
  have hpos : ∀ t ∈ (univ : Finset (α × α)), 0 < c.prob t → 0 < s t := by
    intro t _ ht
    apply mul_pos _ (lt_of_lt_of_le ht (hcY t))
    simp only [w]
    split_ifs with h
    · have : c.prob t ≤ ∑ t ∈ univ.filter (fun t : α × α => t.1 = t.2), c.prob t :=
        Finset.single_le_sum (fun t _ => c.nonneg t) (by simp [h])
      linarith
    · have hle : c.prob t ≤ pe := Finset.single_le_sum (f := c.prob) (fun t _ => c.nonneg t)
        (by simp [h])
      have h2 : 1 < Fintype.card α := Fintype.one_lt_card_iff.2 ⟨t.1, t.2, h⟩
      have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast h2
      apply div_pos (by linarith)
      rw [hd]; linarith
  have hg := gibbs_log univ c.prob s (fun t _ => c.nonneg t)
    (fun t _ => mul_nonneg (hw_nonneg t) (c.snd.nonneg _)) hpos
  rw [hssum, c.sum_eq_one, sub_self] at hg
  -- termwise identity
  have hterm : ∀ t, c.prob t * Real.log (c.prob t / cY t.2) =
      c.prob t * Real.log (w t) - c.prob t * Real.log (s t / c.prob t) := by
    intro t
    rcases (c.nonneg t).eq_or_lt with h | h
    · rw [← h]; simp
    · have hy : 0 < cY t.2 := lt_of_lt_of_le h (hcY t)
      have hs : 0 < s t := hpos t (mem_univ _) h
      have hw : 0 < w t := by
        have := hs; simp only [s] at this
        exact pos_of_mul_pos_left this hy.le
      simp only [s]
      rw [Real.log_div h.ne' hy.ne', Real.log_div (mul_pos hw hy).ne' h.ne', Real.log_mul hw.ne' hy.ne']
      ring
  have hwlog : ∑ t, c.prob t * Real.log (w t) = (1 - pe) * Real.log (1 - pe) + pe * Real.log (pe / d) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun t : α × α => t.1 = t.2)]
    have e1 : ∑ t ∈ univ.filter (fun t : α × α => t.1 = t.2), c.prob t * Real.log (w t) =
        ∑ t ∈ univ.filter (fun t : α × α => t.1 = t.2), c.prob t * Real.log (1 - pe) := by
      apply Finset.sum_congr rfl; intro t ht
      simp [w, (Finset.mem_filter.1 ht).2]
    have e2 : ∑ t ∈ univ.filter (fun t : α × α => ¬ t.1 = t.2), c.prob t * Real.log (w t) =
        ∑ t ∈ univ.filter (fun t : α × α => ¬ t.1 = t.2), c.prob t * Real.log (pe / d) := by
      apply Finset.sum_congr rfl; intro t ht
      simp [w, (Finset.mem_filter.1 ht).2]
    rw [e1, e2, ← Finset.sum_mul, ← Finset.sum_mul]
    have : ∑ t ∈ univ.filter (fun t : α × α => t.1 = t.2), c.prob t = 1 - pe := by linarith
    rw [this]
    rfl
  have hkey : -∑ t, c.prob t * Real.log (c.prob t / cY t.2) ≤
      -(pe * Real.log pe) - (1 - pe) * Real.log (1 - pe) + pe * Real.log d := by
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hwlog]
    have hsplit : pe * Real.log (pe / d) = pe * Real.log pe - pe * Real.log d := by
      rcases hpe0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have h2 : 1 < Fintype.card α := by
          by_contra hh
          have := probNe_eq_zero_of_card_le_one c (by omega)
          rw [← hpe] at this; linarith
        have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast h2
        rw [Real.log_div h0.ne' (by rw [hd]; linarith)]
        ring
    rw [hsplit]
    linarith
  rw [condEntropy_eq_log]
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : binaryEntropy pe + pe * Real.logb 2 d =
      (-(pe * Real.log pe) - (1 - pe) * Real.log (1 - pe) + pe * Real.log d) / Real.log 2 := by
    unfold binaryEntropy; simp only [Real.logb]; ring
  rw [this]
  exact div_le_div_of_nonneg_right hkey hl.le

end WildeQIT.ZhangAudenaert.ZAaux


namespace WildeQIT.ZhangAudenaert.ZAaux

open Finset

lemma entropy_sub_le_condEntropy {α β : Type} [Fintype α] [Fintype β] (c : FinDist (α × β)) :
    entropy c.fst - entropy c.snd ≤ condEntropy c := by
  unfold entropy condEntropy
  have hterm : ∀ x y, c.prob (x, y) * Real.logb 2 (c.prob (x, y) / c.snd.prob y) ≤
      c.prob (x, y) * Real.logb 2 (c.fst.prob x) - c.prob (x, y) * Real.logb 2 (c.snd.prob y) := by
    intro x y
    rcases (c.nonneg (x, y)).eq_or_lt with h | h
    · rw [← h]; simp
    · have hX : c.prob (x, y) ≤ c.fst.prob x := by
        simp only [FinDist.fst_prob]
        exact Finset.single_le_sum (f := fun y => c.prob (x, y)) (fun y _ => c.nonneg (x, y))
          (Finset.mem_univ y)
      have hY : c.prob (x, y) ≤ c.snd.prob y := by
        simp only [FinDist.snd_prob]
        exact Finset.single_le_sum (f := fun x => c.prob (x, y)) (fun x _ => c.nonneg (x, y))
          (Finset.mem_univ x)
      rw [Real.logb_div h.ne' (lt_of_lt_of_le h hY).ne', mul_sub]
      have := Real.logb_le_logb_of_le (b := 2) one_lt_two h hX
      have := mul_le_mul_of_nonneg_left this h.le
      linarith
  have hsum : ∑ x, ∑ y, c.prob (x, y) * Real.logb 2 (c.prob (x, y) / c.snd.prob y) ≤
      ∑ x, c.fst.prob x * Real.logb 2 (c.fst.prob x) - ∑ y, c.snd.prob y * Real.logb 2 (c.snd.prob y) := by
    have e1 : ∑ x, c.fst.prob x * Real.logb 2 (c.fst.prob x) =
        ∑ x, ∑ y, c.prob (x, y) * Real.logb 2 (c.fst.prob x) := by
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_mul]; rfl
    have e2 : ∑ y, c.snd.prob y * Real.logb 2 (c.snd.prob y) =
        ∑ x, ∑ y, c.prob (x, y) * Real.logb 2 (c.snd.prob y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.sum_mul]; rfl
    rw [e1, e2, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro y _
    exact hterm x y
  linarith

/-- Existence of a coupling of `p` and `q` that disagrees with probability `(1/2)‖p − q‖₁`. -/
theorem exists_coupling {α : Type} [Fintype α] [DecidableEq α] (p q : FinDist α) :
    ∃ c : FinDist (α × α), (∀ x, c.fst.prob x = p.prob x) ∧ (∀ y, c.snd.prob y = q.prob y) ∧
      probNe c = (1 / 2) * classicalTraceDist p.prob q.prob := by
  let m : α → ℝ := fun x => min (p.prob x) (q.prob x)
  let a : α → ℝ := fun x => p.prob x - m x
  let b : α → ℝ := fun x => q.prob x - m x
  let T : ℝ := 1 - ∑ x, m x
  have ha0 : ∀ x, 0 ≤ a x := fun x => sub_nonneg.2 (min_le_left _ _)
  have hb0 : ∀ x, 0 ≤ b x := fun x => sub_nonneg.2 (min_le_right _ _)
  have hm0 : ∀ x, 0 ≤ m x := fun x => le_min (p.nonneg x) (q.nonneg x)
  have hasum : ∑ x, a x = T := by
    simp only [a, T, Finset.sum_sub_distrib, p.sum_eq_one]
  have hbsum : ∑ x, b x = T := by
    simp only [b, T, Finset.sum_sub_distrib, q.sum_eq_one]
  have hT0 : 0 ≤ T := hasum ▸ Finset.sum_nonneg fun x _ => ha0 x
  have hab : ∀ x, a x * b x = 0 := by
    intro x
    simp only [a, b, m]
    rcases le_total (p.prob x) (q.prob x) with h | h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h]; ring
  let f : α × α → ℝ := fun t => (if t.1 = t.2 then m t.1 else 0) + a t.1 * b t.2 / T
  have hf0 : ∀ t, 0 ≤ f t := by
    intro t
    apply add_nonneg
    · split_ifs; exact hm0 _; exact le_rfl
    · exact div_nonneg (mul_nonneg (ha0 _) (hb0 _)) hT0
  have hrow : ∀ x, ∑ y, f (x, y) = p.prob x := by
    intro x
    simp only [f, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [← Finset.sum_div, ← Finset.mul_sum, hbsum]
    rcases hT0.eq_or_lt with h | h
    · have : a x = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => ha0 x)).1 (hasum.trans h.symm) x
          (mem_univ x)
        exact this
      rw [← h]; simp only [mul_zero, zero_mul, zero_div, add_zero]; simp only [a] at this; linarith
    · rw [mul_div_assoc, div_self h.ne', mul_one]; simp [a]
  have hcol : ∀ y, ∑ x, f (x, y) = q.prob y := by
    intro y
    simp only [f, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [← Finset.sum_div, ← Finset.sum_mul, hasum]
    rcases hT0.eq_or_lt with h | h
    · have : b y = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hb0 x)).1 (hbsum.trans h.symm) y
          (mem_univ y)
        exact this
      rw [← h]; simp only [mul_zero, zero_mul, zero_div, add_zero]; simp only [b] at this; linarith
    · rw [mul_comm, mul_div_assoc, div_self h.ne', mul_one]; simp [b]
  let c : FinDist (α × α) :=
    { prob := f
      nonneg := hf0
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [hrow]
        exact p.sum_eq_one }
  refine ⟨c, hrow, hcol, ?_⟩
  have h1 := diag_add_probNe c
  rw [sum_filter_diag] at h1
  have hd : ∑ x, c.prob (x, x) = ∑ x, m x := by
    apply Finset.sum_congr rfl; intro x _
    show f (x, x) = m x
    simp [f, hab x]
  have htd : (1 / 2) * classicalTraceDist p.prob q.prob = T := by
    unfold classicalTraceDist
    have : ∀ x, |p.prob x - q.prob x| = p.prob x + q.prob x - 2 * m x := by
      intro x
      simp only [m]
      rcases le_total (p.prob x) (q.prob x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, p.sum_eq_one, q.sum_eq_one, ← Finset.mul_sum]
    simp only [T]; ring
  rw [htd]
  simp only [T]
  linarith

lemma entropy_congr {α : Type} [Fintype α] (p q : FinDist α) (h : ∀ x, p.prob x = q.prob x) :
    entropy p = entropy q := by
  unfold entropy; simp_rw [h]

theorem entropy_sub_le {α : Type} [Fintype α] (p q : FinDist α) :
    entropy p - entropy q ≤
      (1 / 2) * classicalTraceDist p.prob q.prob * Real.logb 2 ((Fintype.card α : ℝ) - 1) +
        binaryEntropy ((1 / 2) * classicalTraceDist p.prob q.prob) := by
  classical
  obtain ⟨c, h1, h2, h3⟩ := exists_coupling p q
  have := entropy_sub_le_condEntropy c
  rw [entropy_congr _ _ h1, entropy_congr _ _ h2] at this
  have hf := fano_core c
  rw [h3] at hf
  linarith

end WildeQIT.ZhangAudenaert.ZAaux


namespace WildeQIT.ZhangAudenaert.ZAaux

open Finset

lemma sum_point {α : Type} [Fintype α] [DecidableEq α] (a0 : α) (g : α → ℝ) (K : ℝ)
    (hg : ∀ x, x ≠ a0 → g x = K) :
    ∑ x, g x = g a0 + ((Fintype.card α : ℝ) - 1) * K := by
  rw [Fintype.sum_eq_add_sum_compl a0]
  have : ∑ x ∈ ({a0} : Finset α)ᶜ, g x = ∑ x ∈ ({a0} : Finset α)ᶜ, K := by
    apply Finset.sum_congr rfl; intro x hx
    exact hg x (by simpa using hx)
  rw [this, Finset.sum_const, Finset.card_compl, Finset.card_singleton, nsmul_eq_mul]
  have : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨a0⟩
  rw [Nat.cast_sub this]
  push_cast; ring

theorem optimality {α : Type} [Fintype α] [Nonempty α] (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hc : 2 ≤ Fintype.card α ∨ T = 0) :
    ∃ p q : FinDist α, (1 / 2) * classicalTraceDist p.prob q.prob = T ∧
      |entropy p - entropy q| =
        T * Real.logb 2 ((Fintype.card α : ℝ) - 1) + binaryEntropy T := by
  classical
  rcases hc with hc | hc
  swap
  · let p : FinDist α :=
      { prob := fun x => if x = Classical.arbitrary α then 1 else 0
        nonneg := fun x => by split_ifs <;> norm_num
        sum_eq_one := by rw [Finset.sum_ite_eq']; simp }
    refine ⟨p, p, ?_, ?_⟩
    · unfold classicalTraceDist; simp [hc]
    · subst hc; simp [binaryEntropy]
  set a0 := Classical.arbitrary α
  set d : ℝ := (Fintype.card α : ℝ) - 1 with hd
  have hd1 : 1 ≤ d := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hc
    rw [hd]; linarith
  let p : FinDist α :=
    { prob := fun x => if x = a0 then 1 else 0
      nonneg := fun x => by split_ifs <;> norm_num
      sum_eq_one := by rw [Finset.sum_ite_eq']; simp }
  let q : FinDist α :=
    { prob := fun x => if x = a0 then 1 - T else T / d
      nonneg := fun x => by
        split_ifs
        · linarith
        · exact div_nonneg hT0 (by linarith)
      sum_eq_one := by
        rw [sum_point a0 _ (T / d) (fun x hx => by simp [hx])]
        simp only [↓reduceIte]
        rw [← hd]; field_simp; ring }
  refine ⟨p, q, ?_, ?_⟩
  · unfold classicalTraceDist
    rw [sum_point a0 _ (T / d) (fun x hx => by simp [p, q, hx, abs_of_nonneg (div_nonneg hT0 (by linarith : (0:ℝ) ≤ d))])]
    simp only [p, q, ↓reduceIte]
    rw [← hd, show (1 : ℝ) - (1 - T) = T by ring, abs_of_nonneg hT0]
    field_simp; ring
  · have hp : entropy p = 0 := by
      unfold entropy
      rw [sum_point a0 _ 0 (fun x hx => by simp [p, hx])]
      simp [p]
    have hq : entropy q = T * Real.logb 2 d + binaryEntropy T := by
      unfold entropy
      rw [sum_point a0 _ (T / d * Real.logb 2 (T / d)) (fun x hx => by simp [q, hx])]
      simp only [q, ↓reduceIte]
      rw [← hd]
      unfold binaryEntropy
      rcases hT0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rw [Real.logb_div h0.ne' (by linarith)]
        field_simp
        ring
    rw [hp, hq, zero_sub, abs_neg, abs_of_nonneg]
    apply add_nonneg
    · exact mul_nonneg hT0 (Real.logb_nonneg one_lt_two hd1)
    · unfold binaryEntropy
      have h1 : T * Real.logb 2 T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT0
        (Real.logb_nonpos one_lt_two hT0 hT1)
      have h2 : (1 - T) * Real.logb 2 (1 - T) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (Real.logb_nonpos one_lt_two (by linarith) (by linarith))
      linarith

end WildeQIT.ZhangAudenaert.ZAaux



namespace WildeQIT.ZhangAudenaert.ZAaux

open Finset

/-- Data processing: for a Markov chain `X → Y → Z`, `H(X|Y) ≤ H(X|Z)`. -/
theorem condEntropy_markov_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : FinDist (α × β × γ)) (hM : p.IsMarkovChain) :
    condEntropy p.margXY ≤ condEntropy p.margXZ := by
  -- marginals
  let pXY : α → β → ℝ := fun x y => ∑ z, p.prob (x, y, z)
  let pXZ : α → γ → ℝ := fun x z => ∑ y, p.prob (x, y, z)
  let pYZ : β → γ → ℝ := fun y z => ∑ x, p.prob (x, y, z)
  let pY : β → ℝ := fun y => ∑ x, ∑ z, p.prob (x, y, z)
  let pZ : γ → ℝ := fun z => ∑ x, ∑ y, p.prob (x, y, z)
  have hXY : ∀ x y z, p.prob (x, y, z) ≤ pXY x y := fun x y z =>
    Finset.single_le_sum (f := fun z => p.prob (x, y, z)) (fun z _ => p.nonneg _) (mem_univ z)
  have hXZ : ∀ x y z, p.prob (x, y, z) ≤ pXZ x z := fun x y z =>
    Finset.single_le_sum (f := fun y => p.prob (x, y, z)) (fun y _ => p.nonneg _) (mem_univ y)
  have hYZ : ∀ x y z, p.prob (x, y, z) ≤ pYZ y z := fun x y z =>
    Finset.single_le_sum (f := fun x => p.prob (x, y, z)) (fun x _ => p.nonneg _) (mem_univ x)
  have hY : ∀ x y z, p.prob (x, y, z) ≤ pY y := fun x y z =>
    (hXY x y z).trans (Finset.single_le_sum (f := fun x => pXY x y)
      (fun x _ => Finset.sum_nonneg fun z _ => p.nonneg _) (mem_univ x))
  have hZ : ∀ x y z, p.prob (x, y, z) ≤ pZ z := fun x y z =>
    (hXZ x y z).trans (Finset.single_le_sum (f := fun x => pXZ x z)
      (fun x _ => Finset.sum_nonneg fun y _ => p.nonneg _) (mem_univ x))
  have eY : ∀ y, p.margXY.snd.prob y = pY y := fun y => rfl
  have eZ : ∀ z, p.margXZ.snd.prob z = pZ z := fun z => rfl
  -- expand the conditional entropies into triple sums
  have h1 : condEntropy p.margXY =
      (-∑ x, ∑ y, ∑ z, p.prob (x, y, z) * Real.log (pXY x y / pY y)) / Real.log 2 := by
    rw [condEntropy_eq_log, Fintype.sum_prod_type]
    congr 2
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    simp only [FinDist.margXY_prob, eY]
    rw [Finset.sum_mul]
  have h2 : condEntropy p.margXZ =
      (-∑ x, ∑ y, ∑ z, p.prob (x, y, z) * Real.log (pXZ x z / pZ z)) / Real.log 2 := by
    rw [condEntropy_eq_log, Fintype.sum_prod_type]
    congr 2
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    simp only [FinDist.margXZ_prob, eZ]
    rw [Finset.sum_mul]
  rw [h1, h2]
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  -- comparison function
  let s : α × β × γ → ℝ := fun t => pYZ t.2.1 t.2.2 * pXZ t.1 t.2.2 / pZ t.2.2
  have hs0 : ∀ t, 0 ≤ s t := fun t => div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => p.nonneg _)
    (Finset.sum_nonneg fun _ _ => p.nonneg _)) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => p.nonneg _)
  have hpos : ∀ t ∈ (univ : Finset (α × β × γ)), 0 < p.prob t → 0 < s t := by
    rintro ⟨x, y, z⟩ _ h
    exact div_pos (mul_pos (lt_of_lt_of_le h (hYZ x y z)) (lt_of_lt_of_le h (hXZ x y z)))
      (lt_of_lt_of_le h (hZ x y z))
  have htrip : ∀ g : α × β × γ → ℝ, ∑ t, g t = ∑ x, ∑ y, ∑ z, g (x, y, z) := by
    intro g
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  have hssum : ∑ t, s t ≤ 1 := by
    have e : ∑ t, s t = ∑ z, (∑ y, pYZ y z) * (∑ x, pXZ x z) / pZ z := by
      rw [htrip]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      rw [Finset.sum_mul_sum, Finset.sum_div, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_div]
    have eYZ : ∀ z, ∑ y, pYZ y z = pZ z := fun z => Finset.sum_comm
    have hZ1 : ∑ z, pZ z = 1 := by
      have := p.sum_eq_one
      rw [htrip] at this
      rw [← this, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
    rw [e, ← hZ1]
    apply Finset.sum_le_sum; intro z _
    rw [eYZ]
    show pZ z * pZ z / pZ z ≤ pZ z
    have hz0 : (0:ℝ) ≤ pZ z := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => p.nonneg (x, y, z)
    rcases hz0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [mul_div_assoc, div_self h.ne', mul_one]
  have hg := gibbs_log univ p.prob s (fun t _ => p.nonneg t) (fun t _ => hs0 t) hpos
  rw [p.sum_eq_one] at hg
  have hterm : ∀ x y z, p.prob (x, y, z) * Real.log (pXZ x z / pZ z) -
      p.prob (x, y, z) * Real.log (pXY x y / pY y) =
      p.prob (x, y, z) * Real.log (s (x, y, z) / p.prob (x, y, z)) := by
    intro x y z
    rcases (p.nonneg (x, y, z)).eq_or_lt with h | h
    · rw [← h]; simp
    · have a1 := lt_of_lt_of_le h (hXY x y z)
      have a2 := lt_of_lt_of_le h (hXZ x y z)
      have a3 := lt_of_lt_of_le h (hYZ x y z)
      have a4 := lt_of_lt_of_le h (hY x y z)
      have a5 := lt_of_lt_of_le h (hZ x y z)
      have hm : p.prob (x, y, z) * pY y = pXY x y * pYZ y z := hM x y z
      have hq : pXY x y / pY y = p.prob (x, y, z) / pYZ y z := by
        rw [div_eq_div_iff a4.ne' a3.ne']; linarith
      rw [hq]
      simp only [s]
      rw [Real.log_div h.ne' a3.ne', Real.log_div a2.ne' a5.ne',
        Real.log_div (div_pos (mul_pos a3 a2) a5).ne' h.ne', Real.log_div (mul_pos a3 a2).ne' a5.ne',
        Real.log_mul a3.ne' a2.ne']
      ring
  have : ∑ x, ∑ y, ∑ z, (p.prob (x, y, z) * Real.log (pXZ x z / pZ z) -
      p.prob (x, y, z) * Real.log (pXY x y / pY y)) ≤ 0 := by
    simp_rw [hterm]
    rw [← htrip (fun t => p.prob t * Real.log (s t / p.prob t))]
    linarith
  simp only [Finset.sum_sub_distrib] at this
  linarith


theorem fano_limit (k : ℝ) :
    Filter.Tendsto (fun pe : ℝ => binaryEntropy pe + pe * Real.logb 2 k) (nhds 0) (nhds 0) := by
  have e : (fun pe : ℝ => binaryEntropy pe + pe * Real.logb 2 k) =
      fun pe => (-(pe * Real.log pe) - ((1 - pe) * Real.log (1 - pe))) / Real.log 2 +
        pe * Real.logb 2 k := by
    funext pe; unfold binaryEntropy; simp only [Real.logb]; ring
  have h1 : Continuous fun pe : ℝ => pe * Real.log pe := Real.continuous_mul_log
  have h2 : Continuous fun pe : ℝ => (1 - pe) * Real.log (1 - pe) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hc : Continuous fun pe : ℝ => (-(pe * Real.log pe) - ((1 - pe) * Real.log (1 - pe))) /
      Real.log 2 + pe * Real.logb 2 k :=
    (((h1.neg).sub h2).div_const _).add (continuous_id.mul continuous_const)
  rw [e]
  have := hc.tendsto 0
  simpa using this

lemma triple_of {α : Type} [Fintype α] [DecidableEq α] (q : FinDist α) (a0 : α) :
    ∃ p : FinDist (α × α × α), p.IsMarkovChain ∧ probNe p.margXZ = 1 - q.prob a0 ∧
      condEntropy p.margXY = entropy q := by
  let δ : α → ℝ := fun y => if y = a0 then 1 else 0
  have hδ : ∑ y, δ y = 1 := by simp [δ]
  have hδ0 : ∀ y, 0 ≤ δ y := fun y => by simp only [δ]; split_ifs <;> norm_num
  let p : FinDist (α × α × α) :=
    { prob := fun t => q.prob t.1 * δ t.2.1 * δ t.2.2
      nonneg := fun t => mul_nonneg (mul_nonneg (q.nonneg _) (hδ0 _)) (hδ0 _)
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, hδ, mul_one, ← Finset.mul_sum, hδ, mul_one]
        exact q.sum_eq_one }
  have eXY : ∀ x y, p.margXY.prob (x, y) = q.prob x * δ y := by
    intro x y
    show ∑ z, q.prob x * δ y * δ z = _
    rw [← Finset.mul_sum, hδ, mul_one]
  have eY : ∀ y, p.margXY.snd.prob y = δ y := by
    intro y
    show ∑ x, p.margXY.prob (x, y) = _
    simp_rw [eXY, ← Finset.sum_mul, q.sum_eq_one, one_mul]
  have eYZ : ∀ y z, p.margYZ.prob (y, z) = δ y * δ z := by
    intro y z
    show ∑ x, q.prob x * δ y * δ z = _
    simp_rw [mul_assoc, ← Finset.sum_mul, q.sum_eq_one, one_mul]
  have eXZ : ∀ x z, p.margXZ.prob (x, z) = q.prob x * δ z := by
    intro x z
    show ∑ y, q.prob x * δ y * δ z = _
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hδ, mul_one]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro x y z
    rw [eY, eXY, eYZ]
    show q.prob x * δ y * δ z * δ y = _
    ring
  · have h := diag_add_probNe p.margXZ
    rw [sum_filter_diag] at h
    simp_rw [eXZ] at h
    have : ∑ x, q.prob x * δ x = q.prob a0 := by simp [δ]
    rw [this] at h
    linarith
  · unfold condEntropy entropy
    congr 1
    apply Finset.sum_congr rfl; intro x _
    simp_rw [eXY, eY]
    simp [δ]

theorem fano_sharp {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (ε : ℝ) (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) (hc : 2 ≤ Fintype.card α ∨ ε = 0) :
    ∃ p : FinDist (α × α × α), p.IsMarkovChain ∧ probNe p.margXZ = ε ∧
      condEntropy p.margXY = binaryEntropy ε + ε * Real.logb 2 ((Fintype.card α : ℝ) - 1) := by
  set a0 := Classical.arbitrary α
  rcases hc with hc | hc
  swap
  · let q : FinDist α :=
      { prob := fun x => if x = a0 then 1 else 0
        nonneg := fun x => by split_ifs <;> norm_num
        sum_eq_one := by rw [Finset.sum_ite_eq']; simp }
    obtain ⟨p, hM, hpe, hH⟩ := triple_of q a0
    refine ⟨p, hM, ?_, ?_⟩
    · rw [hpe, hc]; simp [q]
    · rw [hH, hc]
      unfold entropy
      simp [q, binaryEntropy]
  set d : ℝ := (Fintype.card α : ℝ) - 1 with hd
  have hd1 : 1 ≤ d := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hc
    rw [hd]; linarith
  let q : FinDist α :=
    { prob := fun x => if x = a0 then 1 - ε else ε / d
      nonneg := fun x => by
        split_ifs
        · linarith
        · exact div_nonneg h0 (by linarith)
      sum_eq_one := by
        rw [sum_point a0 _ (ε / d) (fun x hx => by simp [hx])]
        simp only [↓reduceIte]
        rw [← hd]; field_simp; ring }
  obtain ⟨p, hM, hpe, hH⟩ := triple_of q a0
  refine ⟨p, hM, ?_, ?_⟩
  · rw [hpe]; simp [q]
  · rw [hH]
    unfold entropy
    rw [sum_point a0 _ (ε / d * Real.logb 2 (ε / d)) (fun x hx => by simp [q, hx])]
    simp only [q, ↓reduceIte]
    rw [← hd]
    unfold binaryEntropy
    rcases h0.eq_or_lt with h0' | h0'
    · rw [← h0']; simp
    · rw [Real.logb_div h0'.ne' (by linarith)]
      field_simp
      ring

end WildeQIT.ZhangAudenaert.ZAaux


open WildeQIT WildeQIT.ZhangAudenaert in
theorem solution {α : Type} [Fintype α] [DecidableEq α] :
    (∀ (β : Type) [Fintype β] (p : FinDist (α × β × α)), p.IsMarkovChain →
        condEntropy p.margXY ≤ condEntropy p.margXZ ∧
          condEntropy p.margXZ ≤ binaryEntropy (probNe p.margXZ) +
            probNe p.margXZ * Real.logb 2 ((Fintype.card α : ℝ) - 1)) ∧
      Filter.Tendsto
        (fun pe : ℝ => binaryEntropy pe + pe * Real.logb 2 ((Fintype.card α : ℝ) - 1))
        (nhds 0) (nhds 0) ∧
      (Nonempty α → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (2 ≤ Fintype.card α ∨ ε = 0) →
        ∃ p : FinDist (α × α × α), p.IsMarkovChain ∧ probNe p.margXZ = ε ∧
          condEntropy p.margXY = binaryEntropy ε + ε * Real.logb 2 ((Fintype.card α : ℝ) - 1)) := by
  refine ⟨fun β _ p hM => ⟨ZAaux.condEntropy_markov_le p hM, ZAaux.fano_core p.margXZ⟩,
    ZAaux.fano_limit _, fun _ ε h0 h1 hc => ZAaux.fano_sharp ε h0 h1 hc⟩
