-- Prove2me | solution 1 for VecBalPoly.proposition_2_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T22:25:15.101536+00:00
-- url     : https://prove2.me/submissions/a17596ee-69c5-4714-ad58-cc7e5aded298

import Mathlib
import Definitions.hex_7f.hex_13.Def_VecBalPoly_IsClean
import Definitions.hex_ff.hex_89.Def_VecBalPoly_IsPrefixRun
import Definitions.hex_97.hex_b5.Def_MatMulTimeLP_RealRAM
import Definitions.hex_19.hex_f6.Def_VecBalPoly_Admissible
import Definitions.hex_48.hex_6a.Def_VecBalPoly_realOps
import Definitions.hex_64.hex_0a.Def_VecBalPoly_u
import Definitions.hex_62.hex_3a.Def_VecBalPoly_L
import Definitions.hex_78.hex_4c.Def_VecBalPoly_Phi
import Definitions.hex_19.hex_24.Def_VecBalPoly_GoodDir
import Theorems.hex_ed.hex_66.Thm_VecBalPoly_proposition_4_5
import Definitions.hex_6e.hex_4e.Def_VecBalPoly_stateLayout
import Theorems.hex_25.hex_55.Thm_VecBalPoly_lemma_D_1
import Theorems.hex_22.hex_72.Thm_VecBalPoly_lemma_D_2
import Definitions.hex_41.hex_f0.Def_VecBalPoly_Alg22Output
import Definitions.hex_88.hex_26.Def_VecBalPoly_layout
import Theorems.hex_59.hex_e2.Thm_VecBalPoly_proposition_5_1

section
set_option autoImplicit false

namespace VecBalPoly.Dev.Inv

open VecBalPoly Matrix
open Classical

variable {m n : ℕ}

lemma K_eq : (K : ℝ) = 16 := rfl

lemma abs_entry_le_one {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1)
    (i : Fin m) (j : Fin n) : |A i j| ≤ 1 := by
  have h1 : A i j ^ 2 ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun i => A i j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)) (hA j)
  exact (sq_le_one_iff_abs_le_one _).1 h1

/-- Invariants valid for every state, also right after an update (before cleanup). -/
structure Pre (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Prop where
  hx : ∀ j, |st.x j| ≤ 1
  hout : ∀ j, j ∉ st.V → |st.x j| = 1
  hT : ∀ i, st.T i ⊆ st.V
  hdisj : ∀ i, Disjoint (st.T i) (st.Dom i)
  hcov : ∀ i j, A i j ≠ 0 → j ∈ st.T i ∨ j ∈ st.Dom i ∨ j ∉ st.V
  herr : ∀ i, |(∑ j, A i j * st.x j) - d A st i - ∑ j ∈ st.Dom i, A i j * st.x j|
      ≤ ∑ j ∈ st.Dom i, |A i j|
  hacc : ∀ i, st.Dom i = ∅ ∨ ∑ j ∈ st.Dom i, |A i j| + 8 * Real.sqrt (q A st i) ≤ 32

/-- Scale invariant of medium rows. -/
def Sc (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Prop :=
  ∀ i, IsMedium A st i → 0 < st.r i ∧ q A st i ≤ st.r i ^ 2 ∧ st.r i ≤ K

/-! ### Dominant-entry removal -/

abbrev Tri (n : ℕ) := Finset (Fin n) × ℝ × Finset (Fin n)

structure DR (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) (E : ℝ)
    (s0 s : Tri n) : Prop where
  sub : s.1 ⊆ s0.1
  dom : s0.2.2 ⊆ s.2.2
  keep : s.2.1 + ∑ j ∈ s.1, A i j * x j = s0.2.1 + ∑ j ∈ s0.1, A i j * x j
  disj : Disjoint s.1 s.2.2
  union : s.1 ∪ s.2.2 = s0.1 ∪ s0.2.2
  err : |E - ∑ j ∈ s.2.2, A i j * x j| ≤ ∑ j ∈ s.2.2, |A i j|
  acc : s.2.2 = ∅ ∨ ∑ j ∈ s.2.2, |A i j| + 8 * Real.sqrt (∑ j ∈ s.1, A i j ^ 2) ≤ 32

lemma step_scalar (a Q : ℝ) (ha : a ^ 2 ≤ Q) (hdom : Q / 16 < a ^ 2) :
    |a| ≤ 8 * (Real.sqrt Q - Real.sqrt (Q - a ^ 2)) := by
  have hQ : 0 ≤ Q := le_trans (sq_nonneg _) ha
  set s := Real.sqrt Q with hs
  set s' := Real.sqrt (Q - a ^ 2) with hs'
  have h1 : s ^ 2 = Q := Real.sq_sqrt hQ
  have h2 : s' ^ 2 = Q - a ^ 2 := Real.sq_sqrt (by linarith)
  have h3 : 0 ≤ s' := Real.sqrt_nonneg _
  have h4 : s' ≤ s := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  have h0 : 0 ≤ s := Real.sqrt_nonneg _
  have ha0 : 0 < |a| := by
    rw [abs_pos]
    rintro rfl
    simp at hdom ha
    linarith
  have h5 : s ≤ 4 * |a| := by
    have : s ^ 2 ≤ (4 * |a|) ^ 2 := by
      rw [h1, mul_pow, sq_abs]; nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 this
  have h6 : |a| * |a| = (s - s') * (s + s') := by
    rw [← sq, sq_abs]; linear_combination (-1 : ℝ) * h1 + h2
  have h7 : |a| * |a| ≤ (8 * (s - s')) * |a| := by
    rw [h6]
    have : (s - s') * (s + s') ≤ (s - s') * (8 * |a|) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  exact le_of_mul_le_mul_right h7 ha0

lemma DR_round {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) {x : Fin n → ℝ}
    (hx : ∀ j, |x j| ≤ 1) {i : Fin m} {E : ℝ} {s0 s : Tri n} (h : DR A x i E s0 s) :
    DR A x i E s0 (domRound A x i s) := by
  unfold domRound
  split_ifs with hne
  swap
  · exact h
  set j := (s.1.filter (fun j => (∑ k ∈ s.1, A i k ^ 2) / K < A i j ^ 2)).min' hne with hj
  have hjm := Finset.min'_mem _ hne
  rw [← hj, Finset.mem_filter] at hjm
  obtain ⟨hjS, hdom⟩ := hjm
  have hjD : j ∉ s.2.2 := Finset.disjoint_left.1 h.disj hjS
  dsimp only
  constructor
  · exact (Finset.erase_subset _ _).trans h.sub
  · exact h.dom.trans (Finset.subset_insert _ _)
  · rw [← h.keep, ← Finset.sum_erase_add s.1 (fun j => A i j * x j) hjS]; ring
  · rw [Finset.disjoint_insert_right]
    exact ⟨Finset.notMem_erase _ _, Finset.disjoint_of_subset_left (Finset.erase_subset _ _) h.disj⟩
  · rw [← h.union]
    ext k
    by_cases hk : k = j
    · subst hk; simp [hjS]
    · simp [hk]
  · rw [Finset.sum_insert hjD, Finset.sum_insert hjD]
    have h1 := h.err
    have h2 : |A i j * x j| ≤ |A i j| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx j)
    have h3 := abs_sub (E - ∑ j ∈ s.2.2, A i j * x j) (A i j * x j)
    have e : E - (A i j * x j + ∑ j ∈ s.2.2, A i j * x j)
        = (E - ∑ j ∈ s.2.2, A i j * x j) - A i j * x j := by ring
    rw [e]; linarith
  · right
    rw [Finset.sum_insert hjD]
    have hsum : ∑ k ∈ s.1.erase j, A i k ^ 2 = (∑ k ∈ s.1, A i k ^ 2) - A i j ^ 2 := by
      rw [← Finset.sum_erase_add s.1 (fun k => A i k ^ 2) hjS]; ring
    rw [hsum]
    set Q := ∑ k ∈ s.1, A i k ^ 2 with hQ
    have haQ : A i j ^ 2 ≤ Q :=
      Finset.single_le_sum (f := fun k => A i k ^ 2) (fun _ _ => sq_nonneg _) hjS
    rw [K_eq] at hdom
    have hs := step_scalar (A i j) Q haQ hdom
    have hbase : ∑ j ∈ s.2.2, |A i j| + 8 * Real.sqrt Q ≤ 32 := by
      rcases h.acc with he | hh
      · rw [he, Finset.sum_empty, zero_add]
        have ha1 : A i j ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_entry_le_one hA i j)
        have : Real.sqrt Q ≤ 4 := by
          rw [Real.sqrt_le_left (by norm_num)]; linarith
        linarith
      · exact hh
    linarith

lemma DR_iter {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) {x : Fin n → ℝ}
    (hx : ∀ j, |x j| ≤ 1) {i : Fin m} {E : ℝ} {s0 s : Tri n} (h : DR A x i E s0 s) (k : ℕ) :
    DR A x i E s0 ((domRound A x i)^[k] s) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact DR_round hA hx ih

noncomputable def Bad (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (s : Tri n) : Finset (Fin n) :=
  s.1.filter (fun j => (∑ k ∈ s.1, A i k ^ 2) / K < A i j ^ 2)

lemma stable (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) (s : Tri n) (k : ℕ) :
    Bad A i ((domRound A x i)^[k] s) = ∅ ∨ ((domRound A x i)^[k] s).1.card + k ≤ s.1.card := by
  induction k with
  | zero => right; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set t := (domRound A x i)^[k] s with ht
    by_cases hb : Bad A i t = ∅
    · have : domRound A x i t = t := by
        unfold domRound
        rw [dif_neg]
        rw [Finset.not_nonempty_iff_eq_empty]; exact hb
      rw [this]; exact Or.inl hb
    · right
      have hne : (Bad A i t).Nonempty := Finset.nonempty_iff_ne_empty.2 hb
      have hc : t.1.card + k ≤ s.1.card := ih.resolve_left hb
      unfold domRound
      unfold Bad at hne
      rw [dif_pos hne]
      dsimp only
      have hjm := Finset.min'_mem _ hne
      have := Finset.card_erase_add_one (Finset.mem_filter.1 hjm).1
      omega

lemma domRemove_bad (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) (s : Tri n) :
    Bad A i (domRemove A x i s) = ∅ := by
  unfold domRemove
  rcases stable A x i s n with h | h
  · exact h
  · have h1 : s.1.card ≤ n := by
      simpa using Finset.card_le_univ s.1
    have : ((domRound A x i)^[n] s).1 = ∅ := Finset.card_eq_zero.1 (by omega)
    unfold Bad; rw [this]; simp

/-! ### Cleanup -/

/-- What `cleanup` does, given `Pre` (and the scale invariant when not initializing). -/
structure CleanSpec (A : Matrix (Fin m) (Fin n) ℝ) (init : Bool) (st st' : St m n) : Prop where
  pre : Pre A st'
  x_eq : st'.x = st.x
  V_eq : st'.V = Finset.univ.filter (fun j => |st.x j| < 1)
  V_sub : st'.V ⊆ st.V
  T_sub : ∀ i, st'.T i ⊆ st.T i
  d_eq : ∀ i, d A st' i = d A st i
  q_le : ∀ i, q A st' i ≤ q A st i
  spread : ∀ i, ∀ j ∈ st'.T i, A i j ^ 2 ≤ q A st' i / K
  scale : ∀ i, IsMedium A st' i → 0 < st'.r i ∧ q A st' i ≤ st'.r i ^ 2 ∧
    st'.r i ^ 2 < 4 * q A st' i ∧ st'.r i ≤ K
  r_le : init = false → ∀ i, IsMedium A st i → IsMedium A st' i → st'.r i ≤ st.r i

lemma scaleCand_spec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (T : Finset (Fin n))
    (hq : 0 < ∑ j ∈ T, A i j ^ 2) :
    0 < scaleCand A i T ∧ ∑ j ∈ T, A i j ^ 2 ≤ scaleCand A i T ^ 2 ∧
      scaleCand A i T ^ 2 < 4 * ∑ j ∈ T, A i j ^ 2 := by
  obtain ⟨j0, hj0, hj0'⟩ : ∃ j ∈ T, 0 < A i j ^ 2 := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos h
    linarith
  have hT : T.Nonempty := ⟨j0, hj0⟩
  unfold scaleCand
  simp only [dif_pos hT]
  set a := T.sup' hT (fun j => |A i j|) with ha
  have ha0 : 0 < a := by
    have h1 : |A i j0| ≤ a := Finset.le_sup' (fun j => |A i j|) hj0
    have h2 : 0 < |A i j0| := abs_pos.2 (fun h => by rw [h] at hj0'; simp at hj0')
    linarith
  have haq : a ^ 2 ≤ ∑ j ∈ T, A i j ^ 2 := by
    obtain ⟨j1, hj1, e⟩ := Finset.exists_mem_eq_sup' hT (fun j => |A i j|)
    rw [ha, e, sq_abs]
    exact Finset.single_le_sum (f := fun k => A i k ^ 2) (fun _ _ => sq_nonneg _) hj1
  have hex : ∃ k : ℕ, (∑ j ∈ T, A i j ^ 2) ≤ (a * 2 ^ k) ^ 2 := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ j ∈ T, A i j ^ 2) / a ^ 2) (one_lt_two (α := ℝ))
    refine ⟨k, ?_⟩
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [div_lt_iff₀ (by positivity)] at hk
    have h2 : (2 : ℝ) ^ k ≤ (2 ^ k) ^ 2 := by nlinarith
    rw [mul_pow]
    nlinarith [sq_nonneg a]
  rw [dif_pos hex]
  refine ⟨by positivity, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0]; simp; linarith
  · have hmin := Nat.find_min hex (Nat.sub_lt h0 one_pos)
    have e : Nat.find hex = (Nat.find hex - 1) + 1 := by omega
    rw [e, pow_succ (2 : ℝ)]
    push Not at hmin
    have e2 : (a * (2 ^ (Nat.find hex - 1) * 2)) ^ 2 = 4 * (a * 2 ^ (Nat.find hex - 1)) ^ 2 := by
      ring
    rw [e2]; linarith

lemma cleanup_spec {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1)
    (init : Bool) {st : St m n} (hP : Pre A st) (hS : init = false → Sc A st) :
    CleanSpec A init st (cleanup A init st) := by
  set Fz := st.V.filter (fun j => ¬ |st.x j| < 1) with hFz
  set s0 : Fin m → Tri n := fun i =>
    (st.T i \ Fz, st.c i + ∑ j ∈ st.T i ∩ Fz, A i j * st.x j, st.Dom i) with hs0
  set R : Fin m → Tri n := fun i => domRemove A st.x i (s0 i) with hR
  set st' := cleanup A init st with hst'
  have hxx : st'.x = st.x := rfl
  have hV : st'.V = st.V \ Fz := rfl
  have hTT : ∀ i, st'.T i = (R i).1 := fun _ => rfl
  have hcc : ∀ i, st'.c i = (R i).2.1 := fun _ => rfl
  have hrr : ∀ i, st'.r i = newScale A init st (R i).1 i := fun _ => rfl
  have hDD : ∀ i, st'.Dom i = (R i).2.2 := fun _ => rfl
  have hsplit : ∀ i (f : Fin n → ℝ), ∑ j ∈ st.T i \ Fz, f j + ∑ j ∈ st.T i ∩ Fz, f j
      = ∑ j ∈ st.T i, f j := fun i f => by
    rw [add_comm]; exact Finset.sum_inter_add_sum_sdiff _ _ _
  have hDR : ∀ i, DR A st.x i ((∑ j, A i j * st.x j) - d A st i) (s0 i) (R i) := by
    intro i
    refine DR_iter hA hP.hx (s := s0 i) ?_ n
    refine ⟨subset_rfl, subset_rfl, rfl, ?_, rfl, hP.herr i, ?_⟩
    · exact Finset.disjoint_of_subset_left Finset.sdiff_subset (hP.hdisj i)
    · rcases hP.hacc i with h | h
      · exact Or.inl h
      · right
        have : Real.sqrt (∑ j ∈ st.T i \ Fz, A i j ^ 2) ≤ Real.sqrt (q A st i) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun _ _ _ => sq_nonneg _))
        change ∑ j ∈ st.Dom i, |A i j| + 8 * Real.sqrt (∑ j ∈ st.T i \ Fz, A i j ^ 2) ≤ 32
        linarith
  have hTsub : ∀ i, st'.T i ⊆ st.T i \ Fz := fun i => (hDR i).sub
  have hd : ∀ i, d A st' i = d A st i := by
    intro i
    have h1 := (hDR i).keep
    unfold d
    rw [hcc, hTT, hxx, h1]
    simp only [hs0]
    have := hsplit i (fun j => A i j * st.x j)
    linarith
  have hVeq : st'.V = Finset.univ.filter (fun j => |st.x j| < 1) := by
    ext j
    rw [hV]
    simp only [hFz, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_not]
    constructor
    · rintro ⟨h1, h2⟩; exact h2 h1
    · intro h
      refine ⟨?_, fun _ => h⟩
      by_contra hc
      rw [hP.hout j hc] at h
      exact lt_irrefl _ h
  have hq : ∀ i, q A st' i ≤ q A st i := fun i =>
    Finset.sum_le_sum_of_subset_of_nonneg ((hTsub i).trans Finset.sdiff_subset)
      (fun _ _ _ => sq_nonneg _)
  have hpre : Pre A st' := by
    constructor
    · exact hP.hx
    · intro j hj
      rw [hVeq] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm (hP.hx j) hj
    · intro i j hj
      have := hTsub i hj
      rw [Finset.mem_sdiff] at this
      rw [hV, Finset.mem_sdiff]
      exact ⟨hP.hT i this.1, this.2⟩
    · exact fun i => (hDR i).disj
    · intro i j hj
      rcases hP.hcov i j hj with h | h | h
      · by_cases hf : j ∈ Fz
        · right; right; rw [hV, Finset.mem_sdiff]; exact fun hh => hh.2 hf
        · have : j ∈ (R i).1 ∪ (R i).2.2 := by
            rw [(hDR i).union, Finset.mem_union]
            exact Or.inl (Finset.mem_sdiff.2 ⟨h, hf⟩)
          rcases Finset.mem_union.1 this with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inl ((hDR i).dom h))
      · right; right; rw [hV, Finset.mem_sdiff]; exact fun hh => h hh.1
    · intro i
      rw [hd i, hxx, hDD]
      exact (hDR i).err
    · intro i
      exact (hDR i).acc
  have hsc : ∀ i, IsMedium A st' i → (0 < st'.r i ∧ q A st' i ≤ st'.r i ^ 2 ∧
      st'.r i ^ 2 < 4 * q A st' i ∧ st'.r i ≤ K) ∧
      (init = false → IsMedium A st i → st'.r i ≤ st.r i) := by
    intro i hm
    have hm' : 0 < ∑ j ∈ (R i).1, A i j ^ 2 ∧ ∑ j ∈ (R i).1, A i j ^ 2 ≤ K ^ 2 := hm
    have hqq : q A st' i = ∑ j ∈ (R i).1, A i j ^ 2 := rfl
    obtain ⟨c0, c1, c2⟩ := scaleCand_spec A i _ hm'.1
    have hK : ∑ j ∈ (R i).1, A i j ^ 2 ≤ K ^ 2 := hm'.2
    have hK0 : (0:ℝ) < K := by rw [K_eq]; norm_num
    rw [hrr, hqq]
    unfold newScale
    rw [if_pos hm']
    split_ifs with hc
    · refine ⟨⟨lt_min hK0 c0, ?_, ?_, min_le_left _ _⟩, ?_⟩
      · rcases min_cases K (scaleCand A i (R i).1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
      · exact lt_of_le_of_lt (pow_le_pow_left₀ (lt_min hK0 c0).le (min_le_right _ _) 2) c2
      · intro hi hmed
        rcases hc with hc | hc
        · rw [hi] at hc; exact absurd hc Bool.false_ne_true
        · exact absurd hmed.2 (not_le.2 hc)
    · push Not at hc
      obtain ⟨hi, hnl⟩ := hc
      have hi' : init = false := by simpa using hi
      have hmed : IsMedium A st i :=
        ⟨lt_of_lt_of_le hm'.1 (hq i), not_lt.1 hnl⟩
      obtain ⟨r0, r1, r2⟩ := hS hi' i hmed
      have hqle : ∑ j ∈ (R i).1, A i j ^ 2 ≤ st.r i ^ 2 := le_trans (hq i) r1
      refine ⟨⟨lt_min r0 c0, ?_, ?_, le_trans (min_le_left _ _) r2⟩, fun _ _ => min_le_left _ _⟩
      · rcases min_cases (st.r i) (scaleCand A i (R i).1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
          assumption
      · exact lt_of_le_of_lt (pow_le_pow_left₀ (lt_min r0 c0).le (min_le_right _ _) 2) c2
  refine ⟨hpre, hxx, hVeq, ?_, fun i => (hTsub i).trans Finset.sdiff_subset, hd, hq, ?_,
    fun i hm => (hsc i hm).1, fun hi i hmed hm => (hsc i hm).2 hi hmed⟩
  · rw [hV]; exact Finset.sdiff_subset
  · intro i j hj
    have hb := domRemove_bad A st.x i (s0 i)
    by_contra hc
    have : j ∈ Bad A i (R i) := Finset.mem_filter.2 ⟨hj, not_le.1 hc⟩
    rw [hb] at this
    simp at this

/-! ### The update -/

lemma tau_nonneg (n : ℕ) : 0 ≤ tau n := by
  unfold tau eta K Hc; positivity

lemma tstar_nonneg {st : St m n} (hx : ∀ j, |st.x j| ≤ 1) (h : Fin n → ℝ) : 0 ≤ tstar st h := by
  unfold tstar
  split_ifs with hne
  · refine Finset.le_inf' _ _ (fun j _ => div_nonneg ?_ (abs_nonneg _))
    linarith [hx j]
  · exact tau_nonneg n

lemma tstep_nonneg {st : St m n} (hx : ∀ j, |st.x j| ≤ 1) (h : Fin n → ℝ) : 0 ≤ tstep st h :=
  le_min (tau_nonneg n) (tstar_nonneg hx h)

lemma xi_eq (st : St m n) (h : Fin n → ℝ) : xi st h = 1 ∨ xi st h = -1 := by
  unfold xi
  split_ifs
  · exact Or.inl rfl
  · dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inl rfl

lemma abs_xi (st : St m n) (h : Fin n → ℝ) : |xi st h| = 1 := by
  rcases xi_eq st h with e | e <;> rw [e] <;> simp

/-- The segment of the update stays in the cube. -/
lemma segment_cube {st : St m n} (hx : ∀ j, |st.x j| ≤ 1) (h : Fin n → ℝ)
    (hsupp : ∀ j, j ∉ st.V → h j = 0) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (j : Fin n) :
    |st.x j + θ * (xi st h * tstep st h) * h j| ≤ 1 := by
  by_cases hj : h j = 0
  · simp [hj, hx j]
  have hjV : j ∈ st.V := by
    by_contra hc; exact hj (hsupp j hc)
  have ht0 := tstep_nonneg hx h
  have hts : tstep st h ≤ tstar st h := min_le_right _ _
  have hne : (st.V.filter (fun j => h j ≠ 0)).Nonempty := ⟨j, Finset.mem_filter.2 ⟨hjV, hj⟩⟩
  have h2 : tstar st h ≤ (1 - |st.x j|) / |h j| := by
    unfold tstar
    rw [dif_pos hne]
    exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨hjV, hj⟩)
  have h3 : tstep st h * |h j| ≤ 1 - |st.x j| :=
    (le_div_iff₀ (abs_pos.2 hj)).1 (hts.trans h2)
  have h4 : |θ * (xi st h * tstep st h) * h j| ≤ tstep st h * |h j| := by
    rw [abs_mul, abs_mul, abs_mul, abs_xi, abs_of_nonneg h0, abs_of_nonneg ht0, one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht0 h1) (abs_nonneg _)
  have h5 := abs_add_le (st.x j) (θ * (xi st h * tstep st h) * h j)
  linarith

lemma preState_pre {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} (hP : Pre A st)
    (h : Fin n → ℝ) (hsupp : ∀ j, j ∉ st.V → h j = 0) : Pre A (preState st h) := by
  have hxv : ∀ j, (preState st h).x j
      = if j ∈ st.V then st.x j + xi st h * tstep st h * h j else st.x j := fun _ => rfl
  constructor
  · intro j
    rw [hxv]
    split_ifs
    · simpa using segment_cube hP.hx h hsupp 1 zero_le_one le_rfl j
    · exact hP.hx j
  · intro j hj
    have hj' : j ∉ st.V := hj
    rw [hxv, if_neg hj']
    exact hP.hout j hj'
  · exact hP.hT
  · exact hP.hdisj
  · exact hP.hcov
  · intro i
    set Δ := fun j => (preState st h).x j - st.x j with hΔ
    have hΔ0 : ∀ j, j ∉ st.V → Δ j = 0 := fun j hj => by
      simp only [hΔ, hxv, if_neg hj, sub_self]
    have hx' : ∀ j, (preState st h).x j = st.x j + Δ j := fun j => by simp only [hΔ]; ring
    have hkey : ∑ j, A i j * Δ j
        = ∑ j ∈ st.T i, A i j * Δ j + ∑ j ∈ st.Dom i, A i j * Δ j := by
      rw [← Finset.sum_union (hP.hdisj i)]
      refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)).symm
      rw [Finset.mem_union, not_or] at hj
      by_cases ha : A i j = 0
      · simp [ha]
      rcases hP.hcov i j ha with c | c | c
      · exact absurd c hj.1
      · exact absurd c hj.2
      · rw [hΔ0 j c, mul_zero]
    have e : (∑ j, A i j * (preState st h).x j) - d A (preState st h) i
        - ∑ j ∈ (preState st h).Dom i, A i j * (preState st h).x j
        = (∑ j, A i j * st.x j) - d A st i - ∑ j ∈ st.Dom i, A i j * st.x j := by
      have hD : (preState st h).Dom i = st.Dom i := rfl
      have hTT : (preState st h).T i = st.T i := rfl
      have hc : (preState st h).c i = st.c i := rfl
      unfold d
      simp only [hD, hTT, hc, hx', mul_add, Finset.sum_add_distrib]
      rw [hkey]; ring
    rw [e]
    exact hP.herr i
  · exact hP.hacc

/-! ### The states of a run -/

structure Clean (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Prop where
  pre : Pre A st
  V_eq : st.V = Finset.univ.filter (fun j => |st.x j| < 1)
  spread : ∀ i, ∀ j ∈ st.T i, A i j ^ 2 ≤ q A st i / K
  scale : ∀ i, IsMedium A st i → 0 < st.r i ∧ q A st i ≤ st.r i ^ 2 ∧
    st.r i ^ 2 < 4 * q A st i ∧ st.r i ≤ K

lemma Clean.sc {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} (h : Clean A st) : Sc A st :=
  fun i hm => ⟨(h.scale i hm).1, (h.scale i hm).2.1, (h.scale i hm).2.2.2⟩

lemma Clean.isClean {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1)
    {st : St m n} (h : Clean A st) : IsClean A st :=
  ⟨h.pre.hx, h.V_eq, h.pre.hT, h.spread, fun i hm => (h.scale i hm).2, hA⟩

lemma CleanSpec.clean {A : Matrix (Fin m) (Fin n) ℝ} {init : Bool} {st st' : St m n}
    (h : CleanSpec A init st st') : Clean A st' :=
  ⟨h.pre, by rw [h.x_eq]; exact h.V_eq, h.spread, h.scale⟩

lemma initState_pre (A : Matrix (Fin m) (Fin n) ℝ) : Pre A (initState A) := by
  have hd : ∀ i, d A (initState A) i = 0 := fun i => by simp [d, initState]
  constructor
  · simp [initState]
  · intro j hj; exact absurd (Finset.mem_univ j) hj
  · intro i; exact Finset.subset_univ _
  · intro i; simp [initState]
  · intro i j hj; exact Or.inl (by simp [initState, hj])
  · intro i; rw [hd]; simp [initState]
  · intro i; exact Or.inl rfl

lemma init_spec {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) :
    CleanSpec A true (initState A) (cleanup A true (initState A)) :=
  cleanup_spec hA true (initState_pre A) (fun h => absurd h (by simp))

lemma step_spec {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1)
    {st : St m n} (hC : Clean A st) (h : Fin n → ℝ) (hsupp : ∀ j, j ∉ st.V → h j = 0) :
    Pre A (preState st h) ∧ Sc A (preState st h) ∧
      CleanSpec A false (preState st h) (step A st h) := by
  have h1 := preState_pre hC.pre h hsupp
  have h2 : Sc A (preState st h) := hC.sc
  exact ⟨h1, h2, cleanup_spec hA false h1 (fun _ => h2)⟩

lemma run_clean {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1)
    {N : ℕ} {sts : ℕ → St m n} {hs : ℕ → Fin n → ℝ} (hr : IsPrefixRun A N sts hs) :
    ∀ k ≤ N, Clean A (sts k) := by
  intro k
  induction k with
  | zero => intro _; rw [hr.1]; exact (init_spec hA).clean
  | succ k ih =>
    intro hk
    have hC := ih (by omega)
    obtain ⟨_, hg, he⟩ := hr.2 k (by omega)
    rw [he]
    exact (step_spec hA hC (hs k) hg.1).2.2.clean

end VecBalPoly.Dev.Inv

namespace VecBalPoly

open Matrix

end VecBalPoly
end

section
set_option autoImplicit false
set_option linter.all false

/-!
A small structured language over the deterministic part of the real RAM, its compiler to
`MatMulTimeLP.Program`, and total-correctness rules with bounds on steps and real operations.
-/

namespace VecBalPoly.Dev.RAM

open MatMulTimeLP

/-- The memory of the machine (a state without its program counter). -/
structure Mem where
  R : ℕ → ℝ
  N : ℕ → ℕ

/-- Straight-line admissible instructions. -/
inductive Op where
  | rconst (i : ℕ) (q : ℚ)
  | radd (i : ℕ) (j : ℕ) (k : ℕ)
  | rsub (i : ℕ) (j : ℕ) (k : ℕ)
  | rmul (i : ℕ) (j : ℕ) (k : ℕ)
  | rdiv (i : ℕ) (j : ℕ) (k : ℕ)
  | rload (i : ℕ) (j : ℕ)
  | rstore (i : ℕ) (j : ℕ)
  | nconst (i : ℕ) (m : ℕ)
  | nadd (i : ℕ) (j : ℕ) (k : ℕ)
  | nsub (i : ℕ) (j : ℕ) (k : ℕ)
  | nload (i : ℕ) (j : ℕ)
  | nstore (i : ℕ) (j : ℕ)

noncomputable def Op.toInstr : Op → Instr
  | .rconst i q => .rconst i (q : ℝ)
  | .radd i j k => .radd i j k
  | .rsub i j k => .rsub i j k
  | .rmul i j k => .rmul i j k
  | .rdiv i j k => .rdiv i j k
  | .rload i j => .rload i j
  | .rstore i j => .rstore i j
  | .nconst i m => .nconst i m
  | .nadd i j k => .nadd i j k
  | .nsub i j k => .nsub i j k
  | .nload i j => .nload i j
  | .nstore i j => .nstore i j

/-- The effect of a straight-line instruction on the memory. -/
noncomputable def Op.eff : Op → Mem → Mem
  | .rconst i q, m => ⟨Function.update m.R i (q : ℝ), m.N⟩
  | .radd i j k, m => ⟨Function.update m.R i (m.R j + m.R k), m.N⟩
  | .rsub i j k, m => ⟨Function.update m.R i (m.R j - m.R k), m.N⟩
  | .rmul i j k, m => ⟨Function.update m.R i (m.R j * m.R k), m.N⟩
  | .rdiv i j k, m => ⟨Function.update m.R i (m.R j / m.R k), m.N⟩
  | .rload i j, m => ⟨Function.update m.R i (m.R (m.N j)), m.N⟩
  | .rstore i j, m => ⟨Function.update m.R (m.N i) (m.R j), m.N⟩
  | .nconst i v, m => ⟨m.R, Function.update m.N i v⟩
  | .nadd i j k, m => ⟨m.R, Function.update m.N i (m.N j + m.N k)⟩
  | .nsub i j k, m => ⟨m.R, Function.update m.N i (m.N j - m.N k)⟩
  | .nload i j, m => ⟨m.R, Function.update m.N i (m.N (m.N j))⟩
  | .nstore i j, m => ⟨m.R, Function.update m.N (m.N i) (m.N j)⟩

/-- The number of counted real operations of a straight-line instruction. -/
def Op.cost : Op → ℕ
  | .radd _ _ _ => 1
  | .rsub _ _ _ => 1
  | .rmul _ _ _ => 1
  | .rdiv _ _ _ => 1
  | _ => 0

/-- Branch conditions. -/
inductive Cond where
  | rlt (i : ℕ) (j : ℕ)
  | nlt (i : ℕ) (j : ℕ)

def Cond.holds : Cond → Mem → Prop
  | .rlt i j, m => m.R i < m.R j
  | .nlt i j, m => m.N i < m.N j

def Cond.cost : Cond → ℕ
  | .rlt _ _ => 1
  | .nlt _ _ => 0

def Cond.instr : Cond → ℕ → Instr
  | .rlt i j, l => .rblt i j l
  | .nlt i j, l => .nblt i j l

/-- Structured programs. Unconditional jumps of the compiled code use `N[0] < N[1]`. -/
inductive Stmt where
  | skip
  | op (o : Op)
  | seq (a : Stmt) (b : Stmt)
  | ite (c : Cond) (a : Stmt) (b : Stmt)
  | loop (c : Cond) (body : Stmt)

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq a b => a.size + b.size
  | .ite _ a b => a.size + b.size + 2
  | .loop _ body => body.size + 3

/-- Compile a structured program to be placed at offset `off`. -/
noncomputable def compile : Stmt → ℕ → Program
  | .skip, _ => []
  | .op o, _ => [o.toInstr]
  | .seq a b, off => compile a off ++ compile b (off + a.size)
  | .ite c a b, off =>
      [c.instr (off + 1 + b.size + 1)] ++ (compile b (off + 1) ++
        ([Instr.nblt 0 1 (off + 1 + b.size + 1 + a.size)] ++ compile a (off + 1 + b.size + 1)))
  | .loop c body, off =>
      [c.instr (off + 2)] ++ ([Instr.nblt 0 1 (off + 2 + body.size + 1)] ++
        (compile body (off + 2) ++ [Instr.nblt 0 1 off]))

/-- The closed program of a structured program. -/
noncomputable def prog (S : Stmt) : Program := compile S 0 ++ [Instr.halt]

theorem compile_length (S : Stmt) : ∀ off, (compile S off).length = S.size := by
  induction S with
  | skip => intro off; rfl
  | op o => intro off; rfl
  | seq a b iha ihb => intro off; simp [compile, Stmt.size, iha, ihb]
  | ite c a b iha ihb => intro off; simp [compile, Stmt.size, iha, ihb]; lia
  | loop c body ih => intro off; simp [compile, Stmt.size, ih]

theorem op_admissible (o : Op) : InstrAdmissible o.toInstr := by
  cases o <;> simp [Op.toInstr, InstrAdmissible]

theorem cond_admissible (c : Cond) (l : ℕ) : InstrAdmissible (c.instr l) := by
  cases c <;> simp [Cond.instr, InstrAdmissible]

theorem compile_admissible (S : Stmt) : ∀ off, Admissible (compile S off) := by
  unfold Admissible
  induction S with
  | skip => intro off i hi; simp [compile] at hi
  | op o =>
      intro off i hi
      simp only [compile, List.mem_singleton] at hi
      subst hi; exact op_admissible o
  | seq a b iha ihb =>
      intro off i hi
      simp only [compile, List.mem_append] at hi
      rcases hi with h | h
      exacts [iha _ _ h, ihb _ _ h]
  | ite c a b iha ihb =>
      intro off i hi
      simp only [compile, List.mem_append, List.mem_singleton] at hi
      rcases hi with h | h | h | h
      · subst h; exact cond_admissible _ _
      · exact ihb _ _ h
      · subst h; simp [InstrAdmissible]
      · exact iha _ _ h
  | loop c body ih =>
      intro off i hi
      simp only [compile, List.mem_append, List.mem_singleton] at hi
      rcases hi with h | h | h | h
      · subst h; exact cond_admissible _ _
      · subst h; simp [InstrAdmissible]
      · exact ih _ _ h
      · subst h; simp [InstrAdmissible]

theorem prog_admissible (S : Stmt) : Admissible (prog S) := by
  intro i hi
  simp only [prog, List.mem_append, List.mem_singleton] at hi
  rcases hi with h | h
  · exact compile_admissible S 0 i h
  · subst h; simp [InstrAdmissible]

/-- The code `l` sits in `P` at offset `off`. -/
def CodeAt (P : Program) (off : ℕ) (l : List Instr) : Prop :=
  ∃ pre suf : List Instr, P = pre ++ l ++ suf ∧ pre.length = off

theorem CodeAt.left {P : Program} {off : ℕ} {a b : List Instr} (h : CodeAt P off (a ++ b)) :
    CodeAt P off a := by
  obtain ⟨pre, suf, h1, h2⟩ := h
  exact ⟨pre, b ++ suf, by simp [h1], h2⟩

theorem CodeAt.right {P : Program} {off : ℕ} {a b : List Instr} (h : CodeAt P off (a ++ b)) :
    CodeAt P (off + a.length) b := by
  obtain ⟨pre, suf, h1, h2⟩ := h
  exact ⟨pre ++ a, suf, by simp [h1], by simp [h2]⟩

theorem CodeAt.head {P : Program} {off : ℕ} {x : Instr} {l : List Instr}
    (h : CodeAt P off ([x] ++ l)) : P[off]? = some x := by
  obtain ⟨pre, suf, h1, h2⟩ := h
  subst h2
  simp [h1]

theorem CodeAt.tail {P : Program} {off : ℕ} {x : Instr} {l : List Instr}
    (h : CodeAt P off ([x] ++ l)) : CodeAt P (off + 1) l := h.right

/-- `Run P s t r s'`: from `s`, `t` unhalted deterministic steps of `P` lead to `s'`, of which `r`
are counted real operations. -/
inductive Run (P : Program) : State → ℕ → ℕ → State → Prop where
  | refl (s : State) : Run P s 0 0 s
  | snoc {s s1 s2 : State} {t r c : ℕ} : Run P s t r s1 → ¬ IsHalted P s1 →
      (∀ (ω : Tape) (t0 : ℕ), MatMulTimeLP.step P ω t0 s1 = s2) →
      (∀ (_ : DecidablePred (fun o => IsRealOp o)),
        c = if IsRealOp P[s1.pc]? then 1 else 0) →
      Run P s (t + 1) (r + c) s2

theorem Run.trans {P : Program} {s s1 s2 : State} {t1 r1 t2 r2 : ℕ}
    (h1 : Run P s t1 r1 s1) (h2 : Run P s1 t2 r2 s2) : Run P s (t1 + t2) (r1 + r2) s2 := by
  induction h2 with
  | refl => simpa using h1
  | snoc _ hh hs hc ih =>
      rw [← add_assoc, ← add_assoc]
      exact Run.snoc ih hh hs hc

/-- One-MatMulTimeLP.step run from the instruction at the program counter. -/
theorem Run.one {P : Program} {s s' : State} {i : Instr} (hi : P[s.pc]? = some i)
    (hh : i ≠ Instr.halt) (c : ℕ)
    (hs : ∀ (ω : Tape) (t0 : ℕ), MatMulTimeLP.step P ω t0 s = s')
    (hc : ∀ (_ : DecidablePred (fun o => IsRealOp o)),
      c = if IsRealOp (some i) then 1 else 0) :
    Run P s 1 c s' := by
  have h := Run.snoc (P := P) (c := c) (Run.refl s)
    (by simp [IsHalted, hi, hh]) hs (by simpa [hi] using hc)
  simpa using h

theorem run_op {P : Program} {pc : ℕ} (o : Op) (m : Mem) (h : P[pc]? = some o.toInstr) :
    Run P ⟨pc, m.R, m.N⟩ 1 o.cost ⟨pc + 1, (o.eff m).R, (o.eff m).N⟩ := by
  refine Run.one (i := o.toInstr) h ?_ _ ?_ ?_
  · cases o <;> simp [Op.toInstr]
  · intro ω t0
    cases o <;> simp [MatMulTimeLP.step, h, Op.toInstr, Op.eff]
  · intro _
    cases o <;> simp [Op.toInstr, IsRealOp, Op.cost]

theorem run_cond_true {P : Program} {pc l : ℕ} (c : Cond) (m : Mem)
    (h : P[pc]? = some (c.instr l)) (hc : c.holds m) :
    Run P ⟨pc, m.R, m.N⟩ 1 c.cost ⟨l, m.R, m.N⟩ := by
  refine Run.one (i := c.instr l) h ?_ _ ?_ ?_
  · cases c <;> simp [Cond.instr]
  · intro ω t0
    cases c <;> simp only [Cond.holds] at hc <;> simp [MatMulTimeLP.step, h, Cond.instr, hc]
  · intro _
    cases c <;> simp [Cond.instr, IsRealOp, Cond.cost]

theorem run_cond_false {P : Program} {pc l : ℕ} (c : Cond) (m : Mem)
    (h : P[pc]? = some (c.instr l)) (hc : ¬ c.holds m) :
    Run P ⟨pc, m.R, m.N⟩ 1 c.cost ⟨pc + 1, m.R, m.N⟩ := by
  refine Run.one (i := c.instr l) h ?_ _ ?_ ?_
  · cases c <;> simp [Cond.instr]
  · intro ω t0
    cases c <;> simp only [Cond.holds] at hc <;> simp [MatMulTimeLP.step, h, Cond.instr, hc]
  · intro _
    cases c <;> simp [Cond.instr, IsRealOp, Cond.cost]

theorem run_jump {P : Program} {pc l : ℕ} (m : Mem)
    (h : P[pc]? = some (Instr.nblt 0 1 l)) (hc : m.N 0 < m.N 1) :
    Run P ⟨pc, m.R, m.N⟩ 1 0 ⟨l, m.R, m.N⟩ :=
  run_cond_true (Cond.nlt 0 1) m h hc

/-- Big-MatMulTimeLP.step semantics with the exact number of steps and of counted real operations of the
compiled code. -/
inductive Exec : Stmt → Mem → Mem → ℕ → ℕ → Prop where
  | skip (m : Mem) : Exec .skip m m 0 0
  | op (o : Op) (m : Mem) : Exec (.op o) m (o.eff m) 1 o.cost
  | seq {a b : Stmt} {m m1 m2 : Mem} {t1 r1 t2 r2 : ℕ} :
      Exec a m m1 t1 r1 → Exec b m1 m2 t2 r2 → Exec (.seq a b) m m2 (t1 + t2) (r1 + r2)
  | iteT {c : Cond} {a b : Stmt} {m m' : Mem} {t r : ℕ} :
      c.holds m → Exec a m m' t r → Exec (.ite c a b) m m' (1 + t) (c.cost + r)
  | iteF {c : Cond} {a b : Stmt} {m m' : Mem} {t r : ℕ} :
      ¬ c.holds m → Exec b m m' t r → m'.N 0 < m'.N 1 →
      Exec (.ite c a b) m m' (1 + t + 1) (c.cost + r)
  | loopF {c : Cond} {body : Stmt} {m : Mem} :
      ¬ c.holds m → m.N 0 < m.N 1 → Exec (.loop c body) m m 2 c.cost
  | loopT {c : Cond} {body : Stmt} {m m1 m2 : Mem} {t1 r1 t2 r2 : ℕ} :
      c.holds m → Exec body m m1 t1 r1 → m1.N 0 < m1.N 1 → Exec (.loop c body) m1 m2 t2 r2 →
      Exec (.loop c body) m m2 (1 + t1 + 1 + t2) (c.cost + r1 + r2)

/-- The compiled code simulates the big-MatMulTimeLP.step semantics. -/
theorem exec_run {P : Program} {S : Stmt} {m m' : Mem} {t r : ℕ} (h : Exec S m m' t r) :
    ∀ off, CodeAt P off (compile S off) →
      Run P ⟨off, m.R, m.N⟩ t r ⟨off + S.size, m'.R, m'.N⟩ := by
  induction h with
  | skip m => intro off _; exact Run.refl _
  | op o m =>
      intro off hc
      simp only [compile] at hc
      exact run_op o m (CodeAt.head (l := []) (by simpa using hc))
  | seq _ _ iha ihb =>
      intro off hc
      simp only [compile] at hc
      have h1 := iha off hc.left
      have hr := hc.right
      rw [compile_length] at hr
      have h2 := ihb _ hr
      simpa [Stmt.size, add_assoc] using h1.trans h2
  | @iteT c a b m m' t r hcond _ ih =>
      intro off hc
      simp only [compile] at hc
      have h0 := run_cond_true c m hc.head hcond
      have ha := hc.tail.right.tail
      rw [compile_length] at ha
      have h1 := ih _ ha
      have h2 := h0.trans h1
      have e : off + 1 + b.size + 1 + a.size = off + (Stmt.ite c a b).size := by
        simp [Stmt.size]; lia
      rw [e] at h2
      exact h2
  | @iteF c a b m m' t r hcond _ hj ih =>
      intro off hc
      simp only [compile] at hc
      have h0 := run_cond_false c m hc.head hcond
      have hb := hc.tail.left
      have h1 := ih _ hb
      have hj' := hc.tail.right
      rw [compile_length] at hj'
      have h2 := run_jump m' hj'.head hj
      have h3 := (h0.trans h1).trans h2
      have e : off + 1 + b.size + 1 + a.size = off + (Stmt.ite c a b).size := by
        simp [Stmt.size]; (clear * - ; omega)
      rw [e] at h3
      simpa using h3
  | @loopF c body m hcond hj =>
      intro off hc
      simp only [compile] at hc
      have h0 := run_cond_false c m hc.head hcond
      have h1 := run_jump m hc.tail.head hj
      have h2 := h0.trans h1
      have e : off + 2 + body.size + 1 = off + (Stmt.loop c body).size := by
        simp [Stmt.size]; lia
      rw [e] at h2
      simpa using h2
  | @loopT c body m m1 m2 t1 r1 t2 r2 hcond _ hj _ ih1 ih2 =>
      intro off hc
      have hc0 := hc
      simp only [compile] at hc
      have h0 := run_cond_true c m hc.head hcond
      have hb : CodeAt P (off + 2) (compile body (off + 2)) := hc.tail.tail.left
      have h1 := ih1 _ hb
      have hj' := hc.tail.tail.right
      rw [compile_length] at hj'
      have h2 := run_jump m1 (CodeAt.head (l := []) (by simpa using hj')) hj
      have h3 := ih2 off hc0
      have h4 := ((h0.trans h1).trans h2).trans h3
      simpa [add_assoc] using h4

theorem run_stateAt {P : Program} {input : List ℝ} {s : State} {t r : ℕ}
    (h : Run P (MatMulTimeLP.initState input) t r s) (ω : Tape) :
    stateAt P input ω t = s ∧ (∀ k < t, ¬ IsHalted P (stateAt P input ω k)) ∧
      realOps P input ω t = r := by
  classical
  induction h with
  | refl => exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _), by simp [realOps]⟩
  | @snoc s1 s2 t r c _ hh hs hc ih =>
      obtain ⟨e1, e2, e3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · simp only [stateAt, e1]; exact hs _ _
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
        · exact e2 k h
        · subst h; rw [e1]; exact hh
      · unfold realOps at e3 ⊢
        rw [Finset.range_add_one, Finset.filter_insert]
        have hc' := hc (Classical.decPred _)
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp), e3, hc', if_pos]
          rwa [e1] at h
        · rw [e3, hc', if_neg]
          · simp
          · rwa [e1] at h

/-! ### Total-correctness rules -/

/-- From `m`, `S` terminates in a memory satisfying `Q`, within `T` steps and `r` real ops. -/
def Hoare (S : Stmt) (m : Mem) (Q : Mem → Prop) (T r : ℕ) : Prop :=
  ∃ (m' : Mem) (t k : ℕ), Exec S m m' t k ∧ t ≤ T ∧ k ≤ r ∧ Q m'

theorem Hoare.mono {S : Stmt} {m : Mem} {Q Q' : Mem → Prop} {T T' r r' : ℕ}
    (h : Hoare S m Q T r) (hQ : ∀ m', Q m' → Q' m') (hT : T ≤ T') (hr : r ≤ r') :
    Hoare S m Q' T' r' := by
  obtain ⟨m', t, k, he, ht, hk, hq⟩ := h
  exact ⟨m', t, k, he, ht.trans hT, hk.trans hr, hQ _ hq⟩

theorem Hoare.op {o : Op} {m : Mem} {Q : Mem → Prop} (h : Q (o.eff m)) :
    Hoare (.op o) m Q 1 o.cost :=
  ⟨_, _, _, Exec.op o m, le_rfl, le_rfl, h⟩

theorem Hoare.seq {a b : Stmt} {m : Mem} {Q : Mem → Prop} {T1 T2 r1 r2 : ℕ}
    (h : Hoare a m (fun m1 => Hoare b m1 Q T2 r2) T1 r1) :
    Hoare (.seq a b) m Q (T1 + T2) (r1 + r2) := by
  obtain ⟨m1, t1, k1, he1, ht1, hk1, m2, t2, k2, he2, ht2, hk2, hq⟩ := h
  exact ⟨m2, _, _, Exec.seq he1 he2, by lia, by lia, hq⟩

/-- Sequencing with an intermediate assertion. -/
theorem Hoare.seq' {a b : Stmt} {m : Mem} {M Q : Mem → Prop} {T1 T2 r1 r2 : ℕ}
    (h1 : Hoare a m M T1 r1) (h2 : ∀ m1, M m1 → Hoare b m1 Q T2 r2) :
    Hoare (.seq a b) m Q (T1 + T2) (r1 + r2) :=
  Hoare.seq (h1.mono h2 le_rfl le_rfl)

/-- `while c do body`, with an invariant `I` and a decreasing measure `μ`. -/
theorem Hoare.loop {c : Cond} {body : Stmt} {I : Mem → Prop} {μ : Mem → ℕ} {T r : ℕ}
    (hjump : ∀ m, I m → m.N 0 < m.N 1)
    (hbody : ∀ m, I m → c.holds m → Hoare body m (fun m' => I m' ∧ μ m' < μ m) T r)
    (m : Mem) (hI : I m) :
    Hoare (.loop c body) m (fun m' => I m' ∧ ¬ c.holds m')
      (μ m * (T + 2) + 2) (μ m * (r + c.cost) + c.cost) := by
  induction hn : μ m using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    subst hn
    by_cases h : c.holds m
    · obtain ⟨m1, t1, k1, he1, ht1, hk1, hI1, hlt⟩ := hbody m hI h
      obtain ⟨m2, t2, k2, he2, ht2, hk2, hq⟩ := ih (μ m1) hlt m1 hI1 rfl
      refine ⟨m2, _, _, Exec.loopT h he1 (hjump _ hI1) he2, ?_, ?_, hq⟩
      · have : (μ m1 + 1) * (T + 2) ≤ μ m * (T + 2) := Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : (μ m1 + 1) * (r + c.cost) ≤ μ m * (r + c.cost) := Nat.mul_le_mul_right _ hlt
        nlinarith
    · exact ⟨m, _, _, Exec.loopF h (hjump _ hI), by omega, by omega, hI, h⟩

/-! ### Straight-line blocks -/

/-- A list of straight-line instructions. -/
def block : List Op → Stmt
  | [] => .skip
  | o :: l => .seq (.op o) (block l)

noncomputable def effs (l : List Op) (m : Mem) : Mem := l.foldl (fun m o => o.eff m) m

def costs (l : List Op) : ℕ := (l.map Op.cost).sum

theorem exec_block (l : List Op) : ∀ m, Exec (block l) m (effs l m) l.length (costs l) := by
  induction l with
  | nil => intro m; exact Exec.skip m
  | cons o l ih =>
      intro m
      have h := Exec.seq (Exec.op o m) (ih (o.eff m))
      simpa [block, effs, costs, add_comm] using h

/-! ### Counting loops -/

/-- `N[i] := v`. -/
noncomputable def Mem.setN (m : Mem) (i v : ℕ) : Mem := ⟨m.R, Function.update m.N i v⟩

/-- `for N[i] = 0, …, N[n] - 1 do body`; uses `N[0] = 0` and `N[1] = 1`. -/
def forN (i n : ℕ) (body : Stmt) : Stmt :=
  .seq (.op (.nconst i 0)) (.loop (.nlt i n) (.seq body (.op (.nadd i i 1))))

/-- The rule for counting loops. `I k` is the invariant before iteration `k`; it is read on the
memory whose counter cell already holds `k`. -/
theorem Hoare.forN {i n K : ℕ} {body : Stmt} {I : ℕ → Mem → Prop} {T r : ℕ}
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hin : i ≠ n) (m : Mem)
    (hz : m.N 0 = 0) (ho : m.N 1 = 1) (hn : m.N n = K) (hI : I 0 (m.setN i 0))
    (hbody : ∀ k, k < K → ∀ m1 : Mem, I k m1 → m1.N i = k → m1.N n = K → m1.N 0 = 0 →
      m1.N 1 = 1 →
      Hoare body m1 (fun m2 => I (k + 1) (m2.setN i (k + 1)) ∧ m2.N i = k ∧ m2.N n = K ∧
        m2.N 0 = 0 ∧ m2.N 1 = 1) T r) :
    Hoare (forN i n body) m (fun m' => I K m' ∧ m'.N i = K ∧ m'.N n = K ∧ m'.N 0 = 0 ∧
      m'.N 1 = 1) (K * (T + 3) + 3) (K * r) := by
  have hinit : Hoare (.op (.nconst i 0)) m (fun m1 => I (m1.N i) m1 ∧ m1.N i ≤ K ∧ m1.N n = K ∧
      m1.N 0 = 0 ∧ m1.N 1 = 1) 1 0 := by
    apply Hoare.op
    have e : (Op.nconst i 0).eff m = m.setN i 0 := rfl
    rw [e]
    simp [Mem.setN, Function.update_of_ne hin.symm, Function.update_of_ne hi0.symm,
      Function.update_of_ne hi1.symm, hz, ho, hn]
    simpa [Mem.setN] using hI
  have hloop : ∀ m1 : Mem, (I (m1.N i) m1 ∧ m1.N i ≤ K ∧ m1.N n = K ∧ m1.N 0 = 0 ∧ m1.N 1 = 1) →
      Hoare (.loop (.nlt i n) (.seq body (.op (.nadd i i 1)))) m1
        (fun m' => I K m' ∧ m'.N i = K ∧ m'.N n = K ∧ m'.N 0 = 0 ∧ m'.N 1 = 1)
        (K * (T + 3) + 2) (K * r) := by
    intro m1 h1
    have hL := Hoare.loop (c := .nlt i n) (body := .seq body (.op (.nadd i i 1)))
      (I := fun m1 => I (m1.N i) m1 ∧ m1.N i ≤ K ∧ m1.N n = K ∧ m1.N 0 = 0 ∧ m1.N 1 = 1)
      (μ := fun m => K - m.N i) (T := T + 1) (r := r)
      (fun m h => by rw [h.2.2.2.1, h.2.2.2.2]; exact Nat.one_pos)
      (fun m2 h hc => by
        obtain ⟨hI2, _, hn2, hz2, ho2⟩ := h
        simp only [Cond.holds, hn2] at hc
        have hb := hbody _ hc m2 hI2 rfl hn2 hz2 ho2
        have : Hoare (.seq body (.op (.nadd i i 1))) m2 (fun m' =>
            (I (m'.N i) m' ∧ m'.N i ≤ K ∧ m'.N n = K ∧ m'.N 0 = 0 ∧ m'.N 1 = 1) ∧
              K - m'.N i < K - m2.N i) (T + 1) (r + 0) := by
          refine Hoare.seq' hb (fun m3 h3 => ?_)
          obtain ⟨h31, h32, h33, h34, h35⟩ := h3
          apply Hoare.op
          have e : (Op.nadd i i 1).eff m3 = m3.setN i (m2.N i + 1) := by
            simp [Op.eff, Mem.setN, h32, h35]
          rw [e]
          have a1 : (m3.setN i (m2.N i + 1)).N i = m2.N i + 1 := by simp [Mem.setN]
          have a2 : (m3.setN i (m2.N i + 1)).N n = K := by
            simp [Mem.setN, Function.update_of_ne hin.symm, h33]
          have a3 : (m3.setN i (m2.N i + 1)).N 0 = 0 := by
            simp [Mem.setN, Function.update_of_ne hi0.symm, h34]
          have a4 : (m3.setN i (m2.N i + 1)).N 1 = 1 := by
            simp [Mem.setN, Function.update_of_ne hi1.symm, h35]
          rw [a1]
          exact ⟨⟨h31, hc, a2, a3, a4⟩, by lia⟩
        simpa using this)
      m1 h1
    refine hL.mono ?_ ?_ ?_
    · rintro m' ⟨⟨h1, h2, h3, h4, h5⟩, hc⟩
      simp only [Cond.holds, h3, not_lt] at hc
      have : m'.N i = K := le_antisymm h2 hc
      rw [this] at h1
      exact ⟨h1, this, h3, h4, h5⟩
    · have : (K - m1.N i) * (T + 3) ≤ K * (T + 3) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have e : T + 1 + 2 = T + 3 := rfl
      rw [e]; (clear * - this; omega)
    · have : (K - m1.N i) * r ≤ K * r := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      simpa [Cond.cost] using this
  exact (Hoare.seq' (a := .op (.nconst i 0)) hinit hloop).mono (fun _ h => h) (by (clear * - ; omega)) (by (clear * - ; omega))

/-! ### Index multiplication -/

/-- `N[d] := N[a] * N[b]` by repeated addition, with counter cell `c`. -/
def mulN (d a b c : ℕ) : Stmt :=
  .seq (.op (.nconst d 0)) (forN c b (.op (.nadd d d a)))

theorem Hoare.mulN {d a b c : ℕ} (m : Mem) (hz : m.N 0 = 0) (ho : m.N 1 = 1)
    (hd : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c)
    (hc : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ a ∧ c ≠ b) :
    Hoare (mulN d a b c) m
      (fun m' => m' = (m.setN d (m.N a * m.N b)).setN c (m.N b)) (m.N b * 4 + 4) 0 := by
  obtain ⟨d0, d1, da, db, dc⟩ := hd
  obtain ⟨c0, c1, ca, cb⟩ := hc
  have hinit : Hoare (.op (.nconst d 0)) m (fun m1 => m1 = m.setN d 0) 1 0 := by
    apply Hoare.op; rfl
  refine (Hoare.seq' hinit (fun m1 h1 => ?_)).mono (fun _ h => h)
    (show 1 + (m.N b * (1 + 3) + 3) ≤ _ by lia) (show 0 + m.N b * 0 ≤ _ by simp)
  subst h1
  have hloop := Hoare.forN (i := c) (n := b) (K := m.N b) (body := .op (.nadd d d a))
    (I := fun k m2 => m2 = (m.setN d (k * m.N a)).setN c k) (T := 1) (r := 0)
    c0 c1 cb (m.setN d 0)
    (by simp [Mem.setN, Function.update_of_ne d0.symm, hz])
    (by simp [Mem.setN, Function.update_of_ne d1.symm, ho])
    (by simp [Mem.setN, Function.update_of_ne db.symm])
    (by simp)
    (fun k _ m2 hI _ _ _ _ => by
      subst hI
      apply Hoare.op
      have e : (Op.nadd d d a).eff ((m.setN d (k * m.N a)).setN c k)
          = (m.setN d ((k + 1) * m.N a)).setN c k := by
        simp only [Op.eff, Mem.setN, Mem.mk.injEq, true_and]
        funext x
        rcases eq_or_ne x d with h1 | h1
        · subst h1
          rw [Function.update_self, Function.update_of_ne dc,
            Function.update_of_ne dc, Function.update_self, Function.update_of_ne ca.symm,
            Function.update_of_ne da.symm, Function.update_self, add_mul, one_mul]
        · rw [Function.update_of_ne h1]
          rcases eq_or_ne x c with h2 | h2
          · subst h2; simp
          · simp [h1, h2]
      rw [e]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [Mem.setN]
      · simp [Mem.setN]
      · simp [Mem.setN, Function.update_of_ne cb.symm, Function.update_of_ne db.symm]
      · simp [Mem.setN, Function.update_of_ne c0.symm, Function.update_of_ne d0.symm, hz]
      · simp [Mem.setN, Function.update_of_ne c1.symm, Function.update_of_ne d1.symm, ho])
  refine hloop.mono (fun m' h => ?_) le_rfl le_rfl
  rw [h.1, mul_comm]

/-! ### The closed program -/

end VecBalPoly.Dev.RAM
end

section
set_option autoImplicit false
set_option linter.all false

/-!
Relocation of an arbitrary admissible real RAM program into a virtual memory: virtual real cell `i`
is host real cell `4 * i + br`, virtual index cell `i` is host index cell `3 * i + cr`.
-/

namespace VecBalPoly.Dev.Reloc

open VecBalPoly VecBalPoly.Dev.RAM MatMulTimeLP

/-! ### Position-dependent code fragments -/

structure Frag where
  size : ℕ
  code : ℕ → Program
  len : ∀ off, (code off).length = size
  adm : ∀ off, Admissible (code off)

/-- From `m`, the fragment runs to its end in a memory satisfying `Q` with at most `r` real ops. -/
def FH (F : Frag) (m : Mem) (Q : Mem → Prop) (r : ℕ) : Prop :=
  ∀ (P : Program) (off : ℕ), CodeAt P off (F.code off) →
    ∃ (m' : Mem) (t k : ℕ), Run P ⟨off, m.R, m.N⟩ t k ⟨off + F.size, m'.R, m'.N⟩ ∧ k ≤ r ∧ Q m'

theorem FH.mono {F : Frag} {m : Mem} {Q Q' : Mem → Prop} {r r' : ℕ} (h : FH F m Q r)
    (hQ : ∀ m', Q m' → Q' m') (hr : r ≤ r') : FH F m Q' r' := by
  intro P off hc
  obtain ⟨m', t, k, h1, h2, h3⟩ := h P off hc
  exact ⟨m', t, k, h1, h2.trans hr, hQ _ h3⟩

noncomputable def Frag.seq (a b : Frag) : Frag where
  size := a.size + b.size
  code := fun off => a.code off ++ b.code (off + a.size)
  len := fun off => by rw [List.length_append, a.len, b.len]
  adm := fun off i hi => by
    rcases List.mem_append.1 hi with h | h
    exacts [a.adm _ i h, b.adm _ i h]

theorem FH.seq {a b : Frag} {m : Mem} {M Q : Mem → Prop} {r1 r2 : ℕ}
    (h1 : FH a m M r1) (h2 : ∀ m1, M m1 → FH b m1 Q r2) : FH (a.seq b) m Q (r1 + r2) := by
  intro P off hc
  have hc' : CodeAt P off (a.code off ++ b.code (off + a.size)) := hc
  obtain ⟨m1, t1, k1, e1, le1, q1⟩ := h1 P off hc'.left
  have hr := hc'.right
  rw [a.len] at hr
  obtain ⟨m2, t2, k2, e2, le2, q2⟩ := h2 m1 q1 P _ hr
  refine ⟨m2, t1 + t2, k1 + k2, ?_, Nat.add_le_add le1 le2, q2⟩
  have := e1.trans e2
  have e : off + a.size + b.size = off + (a.seq b).size := by
    simp only [Frag.seq]; omega
  rwa [e] at this

noncomputable def Frag.ofStmt (S : Stmt) : Frag where
  size := S.size
  code := fun off => compile S off
  len := fun off => compile_length S off
  adm := fun off => compile_admissible S off

theorem FH.ofExec {S : Stmt} {m m' : Mem} {t k r : ℕ} {Q : Mem → Prop}
    (h : Exec S m m' t k) (hk : k ≤ r) (hq : Q m') : FH (Frag.ofStmt S) m Q r :=
  fun P off hc => ⟨m', t, k, exec_run h off hc, hk, hq⟩

/-- `if N[a] < N[b] then F`. -/
noncomputable def Frag.guard (a b : ℕ) (F : Frag) : Frag where
  size := F.size + 2
  code := fun off => [Instr.nblt a b (off + 2)] ++ ([Instr.nblt 0 1 (off + 2 + F.size)] ++
    F.code (off + 2))
  len := fun off => by simp [F.len]
  adm := fun off i hi => by
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with h | h | h
    · subst h; simp [InstrAdmissible]
    · subst h; simp [InstrAdmissible]
    · exact F.adm _ i h

theorem FH.guard {a b : ℕ} {F : Frag} {m : Mem} {Q : Mem → Prop} {r : ℕ}
    (ht : m.N a < m.N b → FH F m Q r)
    (hf : ¬ m.N a < m.N b → Q m ∧ m.N 0 < m.N 1) : FH (Frag.guard a b F) m Q r := by
  intro P off hc
  have hc' : CodeAt P off ([Instr.nblt a b (off + 2)] ++
      ([Instr.nblt 0 1 (off + 2 + F.size)] ++ F.code (off + 2))) := hc
  have e : off + 2 + F.size = off + (Frag.guard a b F).size := by
    simp only [Frag.guard]; omega
  by_cases h : m.N a < m.N b
  · have s1 := run_cond_true (Cond.nlt a b) m hc'.head h
    have hb : CodeAt P (off + 2) (F.code (off + 2)) := hc'.tail.tail
    obtain ⟨m', t, k, e1, le1, q⟩ := ht h P _ hb
    refine ⟨m', 1 + t, (Cond.nlt a b).cost + k, s1.trans (e ▸ e1), ?_, q⟩
    simp only [Cond.cost]; omega
  · obtain ⟨hq, h01⟩ := hf h
    have s1 := run_cond_false (Cond.nlt a b) m hc'.head h
    have s2 := run_jump m hc'.tail.head h01
    refine ⟨m, 1 + 1, (Cond.nlt a b).cost + 0, e ▸ s1.trans s2, ?_, hq⟩
    simp [Cond.cost]

noncomputable def Frag.prog (F : Frag) : Program := F.code 0 ++ [Instr.halt]

theorem Frag.prog_admissible (F : Frag) : Admissible F.prog := by
  intro i hi
  rcases List.mem_append.1 hi with h | h
  · exact F.adm 0 i h
  · rw [List.mem_singleton] at h; subst h; simp [InstrAdmissible]

theorem FH.run_prog {F : Frag} {input : List ℝ} {Q : Mem → Prop} {r : ℕ}
    (h : FH F ⟨fun i => input.getD i 0, fun _ => 0⟩ Q r) (ω : Tape) :
    ∃ (t : ℕ) (m' : Mem), HaltsAt F.prog input ω t ∧ realOps F.prog input ω t ≤ r ∧
      (stateAt F.prog input ω t).R = m'.R ∧ Q m' := by
  have hc : CodeAt F.prog 0 (F.code 0) := ⟨[], [Instr.halt], by simp [Frag.prog], rfl⟩
  obtain ⟨m', t, k, hr, hk, hq⟩ := h _ _ hc
  have hr' : Run F.prog (MatMulTimeLP.initState input) t k ⟨0 + F.size, m'.R, m'.N⟩ := hr
  obtain ⟨e1, e2, e3⟩ := run_stateAt hr' ω
  refine ⟨t, m', ⟨?_, e2⟩, e3 ▸ hk, by rw [e1], hq⟩
  rw [e1]
  right
  simp [Frag.prog, F.len]

/-! ### Runs of a halting admissible program -/

theorem step_indep {P : Program} (hP : Admissible P) (s : State) (ω ω' : Tape) (t t' : ℕ) :
    MatMulTimeLP.step P ω t s = MatMulTimeLP.step P ω' t' s := by
  unfold MatMulTimeLP.step
  rcases h : P[s.pc]? with _ | ins
  · rfl
  · have := hP ins (List.mem_of_getElem? h)
    cases ins <;> simp_all [InstrAdmissible]

theorem run_of_halts {P : Program} (hP : Admissible P) {input : List ℝ} {ω : Tape} {t : ℕ}
    (h : HaltsAt P input ω t) :
    Run P (MatMulTimeLP.initState input) t (realOps P input ω t) (stateAt P input ω t) := by
  classical
  have key : ∀ k ≤ t, Run P (MatMulTimeLP.initState input) k (realOps P input ω k)
      (stateAt P input ω k) := by
    intro k
    induction k with
    | zero =>
        intro _
        have : realOps P input ω 0 = 0 := by simp [realOps]
        rw [this]
        exact Run.refl _
    | succ k ih =>
        intro hk
        have hr := ih (by omega)
        have hnh : ¬ IsHalted P (stateAt P input ω k) := h.2 k (by omega)
        have e : realOps P input ω (k + 1) = realOps P input ω k
            + (if IsRealOp P[(stateAt P input ω k).pc]? then 1 else 0) := by
          unfold realOps
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with h1
          · rw [Finset.card_insert_of_notMem (by simp)]
          · rfl
        rw [e]
        refine Run.snoc hr hnh (fun ω' t0 => ?_) (fun _ => ?_)
        · exact step_indep hP _ _ _ _ _
        · congr
  exact key t le_rfl

/-! ### Straight-line runs -/

theorem run_ops {P : Program} (l : List Op) : ∀ (off : ℕ) (m : Mem),
    CodeAt P off (l.map Op.toInstr) →
    Run P ⟨off, m.R, m.N⟩ l.length (costs l) ⟨off + l.length, (effs l m).R, (effs l m).N⟩ := by
  induction l with
  | nil => intro off m _; exact Run.refl _
  | cons o l ih =>
      intro off m hc
      have hc' : CodeAt P off ([o.toInstr] ++ l.map Op.toInstr) := hc
      have h1 := run_op o m hc'.head
      have h2 := ih (off + 1) (o.eff m) hc'.tail
      have h3 := h1.trans h2
      have e1 : 1 + l.length = (o :: l).length := by simp [add_comm]
      have e2 : o.cost + costs l = costs (o :: l) := by simp [costs]
      have e3 : off + 1 + l.length = off + (o :: l).length := by simp; omega
      rw [e1, e2, e3] at h3
      exact h3

/-! ### The translation -/

def pad (l : List Op) : List Op := l ++ List.replicate (5 - l.length) (.nconst 901 0)

noncomputable def rq (c : ℝ) : ℚ :=
  open Classical in if h : ∃ q : ℚ, c = (q : ℝ) then h.choose else 0

lemma rq_spec (c : ℝ) (h : ∃ q : ℚ, c = (q : ℝ)) : (rq c : ℝ) = c := by
  unfold rq; rw [dif_pos h]; exact h.choose_spec.symm

/-- The straight-line translation (empty for jumps, halt and inadmissible instructions). -/
noncomputable def trOps (br cr : ℕ) : Instr → List Op
  | .rconst i c => [.rconst (4 * i + br) (rq c)]
  | .radd i j k => [.radd (4 * i + br) (4 * j + br) (4 * k + br)]
  | .rsub i j k => [.rsub (4 * i + br) (4 * j + br) (4 * k + br)]
  | .rmul i j k => [.rmul (4 * i + br) (4 * j + br) (4 * k + br)]
  | .rdiv i j k => [.rdiv (4 * i + br) (4 * j + br) (4 * k + br)]
  | .rload i j => [.nadd 900 (3 * j + cr) (3 * j + cr), .nadd 900 900 900, .nconst 901 br,
      .nadd 900 900 901, .rload (4 * i + br) 900]
  | .rstore i j => [.nadd 900 (3 * i + cr) (3 * i + cr), .nadd 900 900 900, .nconst 901 br,
      .nadd 900 900 901, .rstore 900 (4 * j + br)]
  | .nconst i v => [.nconst (3 * i + cr) v]
  | .nadd i j k => [.nadd (3 * i + cr) (3 * j + cr) (3 * k + cr)]
  | .nsub i j k => [.nsub (3 * i + cr) (3 * j + cr) (3 * k + cr)]
  | .nload i j => [.nadd 900 (3 * j + cr) (3 * j + cr), .nadd 900 900 (3 * j + cr),
      .nconst 901 cr, .nadd 900 900 901, .nload (3 * i + cr) 900]
  | .nstore i j => [.nadd 900 (3 * i + cr) (3 * i + cr), .nadd 900 900 (3 * i + cr),
      .nconst 901 cr, .nadd 900 900 901, .nstore 900 (3 * j + cr)]
  | _ => []

/-- The block of host code of one instruction; `T` maps virtual jump targets, `E` is the exit. -/
noncomputable def blk (br cr : ℕ) (T : ℕ → ℕ) (E : ℕ) : Instr → List Instr
  | .rblt i j l => [.rblt (4 * i + br) (4 * j + br) (T l)] ++
      (List.replicate 4 (Op.nconst 901 0)).map Op.toInstr
  | .nblt i j l => [.nblt (3 * i + cr) (3 * j + cr) (T l)] ++
      (List.replicate 4 (Op.nconst 901 0)).map Op.toInstr
  | .halt => [.nblt 0 1 E] ++ (List.replicate 4 (Op.nconst 901 0)).map Op.toInstr
  | ins => (pad (trOps br cr ins)).map Op.toInstr

lemma blk_length (br cr : ℕ) (T : ℕ → ℕ) (E : ℕ) (ins : Instr) :
    (blk br cr T E ins).length = 5 := by
  cases ins <;> simp [blk, pad, trOps]

lemma blk_adm (br cr : ℕ) (T : ℕ → ℕ) (E : ℕ) (ins : Instr) :
    Admissible (blk br cr T E ins) := by
  have ho : ∀ l : List Op, ∀ i ∈ l.map Op.toInstr, InstrAdmissible i := by
    intro l i hi
    obtain ⟨o, _, rfl⟩ := List.mem_map.1 hi
    exact op_admissible o
  intro i hi
  cases ins <;> simp only [blk] at hi
  case rblt a b l =>
    rcases List.mem_append.1 hi with h | h
    · rw [List.mem_singleton] at h; subst h; simp [InstrAdmissible]
    · exact ho _ _ h
  case nblt a b l =>
    rcases List.mem_append.1 hi with h | h
    · rw [List.mem_singleton] at h; subst h; simp [InstrAdmissible]
    · exact ho _ _ h
  case halt =>
    rcases List.mem_append.1 hi with h | h
    · rw [List.mem_singleton] at h; subst h; simp [InstrAdmissible]
    · exact ho _ _ h
  all_goals exact ho _ _ hi

def tgt (off len l : ℕ) : ℕ := off + 5 * min l len

noncomputable def rcode (br cr : ℕ) (P : Program) (off : ℕ) : Program :=
  P.flatMap (blk br cr (tgt off P.length) (off + 5 * P.length))

lemma flatMap_len5 (f : Instr → List Instr) (hf : ∀ i, (f i).length = 5) (l : List Instr) :
    (l.flatMap f).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, hf, ih]; omega

noncomputable def reloc (br cr : ℕ) (P : Program) : Frag where
  size := 5 * P.length
  code := rcode br cr P
  len := fun off => flatMap_len5 _ (fun i => blk_length _ _ _ _ i) P
  adm := fun off i hi => by
    obtain ⟨a, _, h⟩ := List.mem_flatMap.1 hi
    exact blk_adm _ _ _ _ a i h

lemma codeAt_blk (br cr : ℕ) (P : Program) (P' : Program) (off : ℕ)
    (hc : CodeAt P' off (rcode br cr P off)) (j : ℕ) (ins : Instr) (hj : P[j]? = some ins) :
    CodeAt P' (off + 5 * j) (blk br cr (tgt off P.length) (off + 5 * P.length) ins) := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hj
  set f := blk br cr (tgt off P.length) (off + 5 * P.length) with hf
  have hsplit : P = P.take j ++ (ins :: P.drop (j + 1)) := by
    rw [← he, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have h1 : rcode br cr P off = (P.take j).flatMap f ++ (f ins ++ (P.drop (j + 1)).flatMap f) := by
    unfold rcode
    rw [← hf]
    conv_lhs => rw [hsplit]
    rw [← hsplit, ← List.flatMap_cons, ← List.flatMap_append, ← hsplit]
  rw [h1] at hc
  have h2 := hc.right.left
  have hl : ((P.take j).flatMap f).length = 5 * j := by
    rw [flatMap_len5 f (fun i => blk_length _ _ _ _ i), List.length_take,
      Nat.min_eq_left hlt.le]
  rwa [hl] at h2

/-! ### The simulation -/

structure Sim (br cr : ℕ) (h : Mem) (R : ℕ → ℝ) (N : ℕ → ℕ) : Prop where
  R : ∀ i, h.R (4 * i + br) = R i
  N : ∀ i, h.N (3 * i + cr) = N i

/-- Host cells outside the virtual region and the scratch cells are unchanged. -/
structure Fr (br cr : ℕ) (h h' : Mem) : Prop where
  R : ∀ a, a % 4 ≠ br → h'.R a = h.R a
  N : ∀ a, a ≠ 900 → a ≠ 901 → (∀ i, a ≠ 3 * i + cr) → h'.N a = h.N a

lemma Fr.refl (br cr : ℕ) (h : Mem) : Fr br cr h h := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma Fr.trans {br cr : ℕ} {a b c : Mem} (h1 : Fr br cr a b) (h2 : Fr br cr b c) :
    Fr br cr a c :=
  ⟨fun x hx => by rw [h2.R x hx, h1.R x hx],
    fun x a b c => by rw [h2.N x a b c, h1.N x a b c]⟩

section
variable {br cr : ℕ}

lemma upd_R (hbr : br < 4) {h : Mem} {R : ℕ → ℝ} (hR : ∀ i, h.R (4 * i + br) = R i)
    (i : ℕ) (v : ℝ) : (∀ j, Function.update h.R (4 * i + br) v (4 * j + br)
      = Function.update R i v j) ∧
    (∀ a, a % 4 ≠ br → Function.update h.R (4 * i + br) v a = h.R a) := by
  refine ⟨fun j => ?_, fun a ha => ?_⟩
  · rcases eq_or_ne j i with e | e
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne (by omega), hR]
  · rw [Function.update_of_ne]
    omega

lemma upd_N {h : ℕ → ℕ} {N : ℕ → ℕ} (hN : ∀ i, h (3 * i + cr) = N i)
    (i : ℕ) (v : ℕ) : (∀ j, Function.update h (3 * i + cr) v (3 * j + cr)
      = Function.update N i v j) ∧
    (∀ a, (∀ k, a ≠ 3 * k + cr) → Function.update h (3 * i + cr) v a = h a) := by
  refine ⟨fun j => ?_, fun a ha => ?_⟩
  · rcases eq_or_ne j i with e | e
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne (by omega), hN]
  · rw [Function.update_of_ne (ha i)]

end

/-- The effect of a straight-line block on the host simulates one virtual step. -/
lemma sim_ops {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) (P : Program) (ω : Tape) (t0 : ℕ)
    (v : State) (ins : Instr) (hi : P[v.pc]? = some ins) (ha : InstrAdmissible ins)
    (h1 : ins ≠ Instr.halt) (h2 : ∀ i j l, ins ≠ Instr.rblt i j l)
    (h3 : ∀ i j l, ins ≠ Instr.nblt i j l)
    (h : Mem) (hs : Sim br cr h v.R v.N) :
    (MatMulTimeLP.step P ω t0 v).pc = v.pc + 1 ∧
    Sim br cr (effs (pad (trOps br cr ins)) h) (MatMulTimeLP.step P ω t0 v).R (MatMulTimeLP.step P ω t0 v).N ∧
    Fr br cr h (effs (pad (trOps br cr ins)) h) ∧
    (∀ (_ : DecidablePred (fun o => IsRealOp o)),
      costs (pad (trOps br cr ins)) = if IsRealOp (some ins) then 1 else 0) := by
  obtain ⟨hR, hN⟩ := hs
  have e900 : ∀ k, 3 * k + cr ≠ 900 := fun k => by omega
  have e901 : ∀ k, 3 * k + cr ≠ 901 := fun k => by omega
  have padN : ∀ (n : ℕ) (m : Mem), (effs (List.replicate n (Op.nconst 901 0)) m).R = m.R ∧
      ∀ a, a ≠ 901 → (effs (List.replicate n (Op.nconst 901 0)) m).N a = m.N a := by
    intro n
    induction n with
    | zero => intro m; exact ⟨rfl, fun _ _ => rfl⟩
    | succ n ih =>
        intro m
        have e : effs (List.replicate (n + 1) (Op.nconst 901 0)) m
            = effs (List.replicate n (Op.nconst 901 0)) ((Op.nconst 901 0).eff m) := rfl
        obtain ⟨a, b⟩ := ih ((Op.nconst 901 0).eff m)
        rw [e]
        refine ⟨by rw [a]; rfl, fun x hx => ?_⟩
        rw [b x hx]
        exact Function.update_of_ne hx _ _
  have effs_app : ∀ (a b : List Op) (m : Mem), effs (a ++ b) m = effs b (effs a m) := by
    intro a b m; simp [effs, List.foldl_append]
  -- it suffices to treat the unpadded translation
  have reduce : ∀ (m1 : Mem) (R' : ℕ → ℝ) (N' : ℕ → ℕ),
      effs (trOps br cr ins) h = m1 → (∀ i, m1.R (4 * i + br) = R' i) →
      (∀ i, m1.N (3 * i + cr) = N' i) → (∀ a, a % 4 ≠ br → m1.R a = h.R a) →
      (∀ a, a ≠ 900 → a ≠ 901 → (∀ i, a ≠ 3 * i + cr) → m1.N a = h.N a) →
      Sim br cr (effs (pad (trOps br cr ins)) h) R' N' ∧
        Fr br cr h (effs (pad (trOps br cr ins)) h) := by
    intro m1 R' N' e a b c d
    unfold pad
    rw [effs_app, e]
    obtain ⟨pR, pN⟩ := padN (5 - (trOps br cr ins).length) m1
    refine ⟨⟨fun i => by rw [pR]; exact a i, fun i => by rw [pN _ (e901 i)]; exact b i⟩,
      ⟨fun x hx => by rw [pR]; exact c x hx, fun x x0 x1 x2 => by rw [pN x x1]; exact d x x0 x1 x2⟩⟩
  have costpad : costs (pad (trOps br cr ins)) = costs (trOps br cr ins) := by
    simp [pad, costs, Op.cost]
  rw [costpad]
  have realcase : ∀ (i : ℕ) (x : ℝ) (y : ℝ), x = y →
      MatMulTimeLP.step P ω t0 v = ⟨v.pc + 1, Function.update v.R i y, v.N⟩ →
      effs (trOps br cr ins) h = ⟨Function.update h.R (4 * i + br) x, h.N⟩ →
      (MatMulTimeLP.step P ω t0 v).pc = v.pc + 1 ∧
      Sim br cr (effs (pad (trOps br cr ins)) h) (MatMulTimeLP.step P ω t0 v).R (MatMulTimeLP.step P ω t0 v).N ∧
      Fr br cr h (effs (pad (trOps br cr ins)) h) := by
    intro i x y hxy hst he
    subst hxy
    rw [hst]
    obtain ⟨u1, u2⟩ := upd_R hbr hR i x
    exact ⟨rfl, reduce _ _ _ he u1 hN u2 (fun _ _ _ _ => rfl)⟩
  have idxcase : ∀ (i x : ℕ) (N0 : ℕ → ℕ),
      MatMulTimeLP.step P ω t0 v = ⟨v.pc + 1, v.R, Function.update v.N i x⟩ →
      effs (trOps br cr ins) h = ⟨h.R, Function.update N0 (3 * i + cr) x⟩ →
      (∀ j, N0 (3 * j + cr) = v.N j) →
      (∀ a, a ≠ 900 → a ≠ 901 → N0 a = h.N a) →
      (MatMulTimeLP.step P ω t0 v).pc = v.pc + 1 ∧
      Sim br cr (effs (pad (trOps br cr ins)) h) (MatMulTimeLP.step P ω t0 v).R (MatMulTimeLP.step P ω t0 v).N ∧
      Fr br cr h (effs (pad (trOps br cr ins)) h) := by
    intro i x N0 hst he hN0 hfr
    rw [hst]
    obtain ⟨u1, u2⟩ := upd_N (cr := cr) hN0 i x
    refine ⟨rfl, reduce _ _ _ he hR u1 (fun _ _ => rfl) (fun a a0 a1 a2 => ?_)⟩
    change Function.update N0 (3 * i + cr) x a = h.N a
    rw [u2 a a2, hfr a a0 a1]
  have assoc : ∀ {A B C D : Prop}, (A ∧ B ∧ C) → D → A ∧ B ∧ C ∧ D :=
    fun h d => ⟨h.1, h.2.1, h.2.2, d⟩
  cases ins with
  | halt => exact absurd rfl h1
  | rblt i j l => exact absurd rfl (h2 i j l)
  | nblt i j l => exact absurd rfl (h3 i j l)
  | rsqrt i j => exact absurd ha (by simp [InstrAdmissible])
  | gauss i => exact absurd ha (by simp [InstrAdmissible])
  | unif i => exact absurd ha (by simp [InstrAdmissible])
  | rconst i c =>
      refine assoc (realcase i (rq c : ℝ) c (rq_spec c ha) (by simp [MatMulTimeLP.step, hi]) rfl)
        (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | radd i j k =>
      refine assoc (realcase i (h.R (4 * j + br) + h.R (4 * k + br)) _ (by rw [hR, hR])
        (by simp [MatMulTimeLP.step, hi]) rfl) (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | rsub i j k =>
      refine assoc (realcase i (h.R (4 * j + br) - h.R (4 * k + br)) _ (by rw [hR, hR])
        (by simp [MatMulTimeLP.step, hi]) rfl) (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | rmul i j k =>
      refine assoc (realcase i (h.R (4 * j + br) * h.R (4 * k + br)) _ (by rw [hR, hR])
        (by simp [MatMulTimeLP.step, hi]) rfl) (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | rdiv i j k =>
      refine assoc (realcase i (h.R (4 * j + br) / h.R (4 * k + br)) _ (by rw [hR, hR])
        (by simp [MatMulTimeLP.step, hi]) rfl) (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | nconst i x =>
      refine assoc (idxcase i x h.N (by simp [MatMulTimeLP.step, hi]) rfl hN (fun _ _ _ => rfl))
        (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
  | nadd i j k =>
      refine assoc (idxcase i (v.N j + v.N k) h.N (by simp [MatMulTimeLP.step, hi]) ?_ hN (fun _ _ _ => rfl))
        (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      simp [trOps, effs, Op.eff, hN]
  | nsub i j k =>
      refine assoc (idxcase i (v.N j - v.N k) h.N (by simp [MatMulTimeLP.step, hi]) ?_ hN (fun _ _ _ => rfl))
        (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      simp [trOps, effs, Op.eff, hN]
  | rload i j =>
      refine assoc ?_ (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      set a := v.N j with haa
      set N1 := Function.update (Function.update h.N 900 (4 * a + br)) 901 br with hN1
      have he : effs (trOps br cr (.rload i j)) h
          = ⟨Function.update h.R (4 * i + br) (h.R (4 * a + br)), N1⟩ := by
        have e1 : a + a + (a + a) + br = 4 * a + br := by omega
        simp only [trOps, effs, List.foldl_cons, List.foldl_nil, Op.eff, Mem.mk.injEq, hN1]
        have f1 : Function.update (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * j + cr) + h.N (3 * j + cr))) 900
              (Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900
                + Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900)) 901 br) 900
              (a + a + (a + a) + br)
            = Function.update (Function.update h.N 900 (4 * a + br)) 901 br := by
          funext x
          simp only [Function.update_apply]
          split_ifs <;> omega
        have f2 : (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * j + cr) + h.N (3 * j + cr))) 900
              (Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900
                + Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900)) 901 br) 900
            = a + a + (a + a) := by
          simp [Function.update_apply, hN j, ← haa]
        have f3 : (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * j + cr) + h.N (3 * j + cr))) 900
              (Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900
                + Function.update h.N 900 (h.N (3 * j + cr) + h.N (3 * j + cr)) 900)) 901 br) 901
            = br := by simp
        rw [f2, f3, f1]
        have f4 : Function.update (Function.update h.N 900 (4 * a + br)) 901 br 900
            = 4 * a + br := by simp [Function.update_apply]
        rw [f4]
        exact ⟨rfl, rfl⟩
      have hst : MatMulTimeLP.step P ω t0 v = ⟨v.pc + 1, Function.update v.R i (v.R a), v.N⟩ := by
        simp [MatMulTimeLP.step, hi, ← haa]
      rw [hst]
      obtain ⟨u1, u2⟩ := upd_R hbr hR i (h.R (4 * a + br))
      refine ⟨rfl, reduce _ _ _ he (fun x => (u1 x).trans (by rw [hR])) (fun x => ?_) u2
        (fun x x0 x1 _ => ?_)⟩
      · change N1 (3 * x + cr) = v.N x
        rw [hN1, Function.update_of_ne (e901 x), Function.update_of_ne (e900 x), hN]
      · change N1 x = h.N x
        rw [hN1, Function.update_of_ne x1, Function.update_of_ne x0]
  | rstore i j =>
      refine assoc ?_ (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      set a := v.N i with haa
      set N1 := Function.update (Function.update h.N 900 (4 * a + br)) 901 br with hN1
      have he : effs (trOps br cr (.rstore i j)) h
          = ⟨Function.update h.R (4 * a + br) (h.R (4 * j + br)), N1⟩ := by
        simp only [trOps, effs, List.foldl_cons, List.foldl_nil, Op.eff, Mem.mk.injEq, hN1]
        have f2 : (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * i + cr) + h.N (3 * i + cr))) 900
              (Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900
                + Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900)) 901 br) 900
            = a + a + (a + a) := by
          simp [Function.update_apply, hN i, ← haa]
        have f3 : (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * i + cr) + h.N (3 * i + cr))) 900
              (Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900
                + Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900)) 901 br) 901
            = br := by simp
        have f1 : Function.update (Function.update (Function.update (Function.update h.N 900
              (h.N (3 * i + cr) + h.N (3 * i + cr))) 900
              (Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900
                + Function.update h.N 900 (h.N (3 * i + cr) + h.N (3 * i + cr)) 900)) 901 br) 900
              (a + a + (a + a) + br)
            = Function.update (Function.update h.N 900 (4 * a + br)) 901 br := by
          funext x
          simp only [Function.update_apply, hN i, ← haa]
          split_ifs <;> omega
        rw [f2, f3, f1]
        have f4 : Function.update (Function.update h.N 900 (4 * a + br)) 901 br 900
            = 4 * a + br := by simp [Function.update_apply]
        rw [f4]
        exact ⟨rfl, rfl⟩
      have hst : MatMulTimeLP.step P ω t0 v = ⟨v.pc + 1, Function.update v.R a (v.R j), v.N⟩ := by
        simp [MatMulTimeLP.step, hi, ← haa]
      rw [hst]
      obtain ⟨u1, u2⟩ := upd_R hbr hR a (h.R (4 * j + br))
      refine ⟨rfl, reduce _ _ _ he (fun x => (u1 x).trans (by rw [hR])) (fun x => ?_) u2
        (fun x x0 x1 _ => ?_)⟩
      · change N1 (3 * x + cr) = v.N x
        rw [hN1, Function.update_of_ne (e901 x), Function.update_of_ne (e900 x), hN]
      · change N1 x = h.N x
        rw [hN1, Function.update_of_ne x1, Function.update_of_ne x0]
  | nload i j =>
      refine assoc ?_ (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      set a := v.N j with haa
      set N0 := Function.update (Function.update h.N 900 (3 * a + cr)) 901 cr with hN0
      have hN0v : ∀ x, N0 (3 * x + cr) = v.N x := fun x => by
        rw [hN0, Function.update_of_ne (e901 x), Function.update_of_ne (e900 x), hN]
      have hN0f : ∀ x, x ≠ 900 → x ≠ 901 → N0 x = h.N x := fun x x0 x1 => by
        rw [hN0, Function.update_of_ne x1, Function.update_of_ne x0]
      refine idxcase i (v.N a) N0 (by simp [MatMulTimeLP.step, hi, ← haa]) ?_ hN0v hN0f
      have pre : effs [Op.nadd 900 (3 * j + cr) (3 * j + cr), .nadd 900 900 (3 * j + cr),
          .nconst 901 cr, .nadd 900 900 901] h = ⟨h.R, N0⟩ := by
        simp only [effs, List.foldl_cons, List.foldl_nil, Op.eff, Mem.mk.injEq, true_and, hN0]
        funext x
        have g : 3 * j + cr ≠ 900 := e900 j
        simp only [Function.update_apply, if_neg g, hN j, ← haa]
        split_ifs <;> omega
      have e : effs (trOps br cr (.nload i j)) h
          = (Op.nload (3 * i + cr) 900).eff (effs [Op.nadd 900 (3 * j + cr) (3 * j + cr),
            .nadd 900 900 (3 * j + cr), .nconst 901 cr, .nadd 900 900 901] h) := rfl
      rw [e, pre]
      have f : N0 900 = 3 * a + cr := by simp [hN0, Function.update_apply]
      simp only [Op.eff, f, hN0v]
  | nstore i j =>
      refine assoc ?_ (fun _ => by simp [trOps, costs, Op.cost, IsRealOp])
      set a := v.N i with haa
      set N0 := Function.update (Function.update h.N 900 (3 * a + cr)) 901 cr with hN0
      have hN0v : ∀ x, N0 (3 * x + cr) = v.N x := fun x => by
        rw [hN0, Function.update_of_ne (e901 x), Function.update_of_ne (e900 x), hN]
      have hN0f : ∀ x, x ≠ 900 → x ≠ 901 → N0 x = h.N x := fun x x0 x1 => by
        rw [hN0, Function.update_of_ne x1, Function.update_of_ne x0]
      refine idxcase a (v.N j) N0 (by simp [MatMulTimeLP.step, hi, ← haa]) ?_ hN0v hN0f
      have pre : effs [Op.nadd 900 (3 * i + cr) (3 * i + cr), .nadd 900 900 (3 * i + cr),
          .nconst 901 cr, .nadd 900 900 901] h = ⟨h.R, N0⟩ := by
        simp only [effs, List.foldl_cons, List.foldl_nil, Op.eff, Mem.mk.injEq, true_and, hN0]
        funext x
        have g : 3 * i + cr ≠ 900 := e900 i
        simp only [Function.update_apply, if_neg g, hN i, ← haa]
        split_ifs <;> omega
      have e : effs (trOps br cr (.nstore i j)) h
          = (Op.nstore 900 (3 * j + cr)).eff (effs [Op.nadd 900 (3 * i + cr) (3 * i + cr),
            .nadd 900 900 (3 * i + cr), .nconst 901 cr, .nadd 900 900 901] h) := rfl
      rw [e, pre]
      have f : N0 900 = 3 * a + cr := by simp [hN0, Function.update_apply]
      simp only [Op.eff, f, hN0v]

lemma pad_length (br cr : ℕ) (ins : Instr) : (pad (trOps br cr ins)).length = 5 := by
  cases ins <;> simp [pad, trOps]

/-- The nops after a branch which was not taken. -/
lemma run_nops {P : Program} (off : ℕ) (m : Mem)
    (hc : CodeAt P off ((List.replicate 4 (Op.nconst 901 0)).map Op.toInstr)) :
    ∃ m' : Mem, Run P ⟨off, m.R, m.N⟩ 4 0 ⟨off + 4, m'.R, m'.N⟩ ∧ m'.R = m.R ∧
      ∀ a, a ≠ 901 → m'.N a = m.N a := by
  have h := run_ops _ off m hc
  refine ⟨_, h, rfl, fun a ha => ?_⟩
  simp [effs, Op.eff, List.replicate, Function.update_of_ne ha]

lemma sim_step {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) (P P' : Program) (off : ℕ)
    (hc : CodeAt P' off (rcode br cr P off)) (ω : Tape) (t0 : ℕ) (v : State) (ins : Instr)
    (hi : P[v.pc]? = some ins) (ha : InstrAdmissible ins) (h1 : ins ≠ Instr.halt)
    (h : Mem) (hs : Sim br cr h v.R v.N) (z : h.N 0 = 0) (o : h.N 1 = 1) :
    ∃ (h' : Mem) (t k : ℕ),
      Run P' ⟨tgt off P.length v.pc, h.R, h.N⟩ t k
        ⟨tgt off P.length (MatMulTimeLP.step P ω t0 v).pc, h'.R, h'.N⟩ ∧
      Sim br cr h' (MatMulTimeLP.step P ω t0 v).R (MatMulTimeLP.step P ω t0 v).N ∧ Fr br cr h h' ∧
      (∀ (_ : DecidablePred (fun o => IsRealOp o)), k = if IsRealOp (some ins) then 1 else 0) := by
  classical
  have hlt : v.pc < P.length := (List.getElem?_eq_some_iff.1 hi).1
  have e0 : tgt off P.length v.pc = off + 5 * v.pc := by
    unfold tgt; rw [Nat.min_eq_left hlt.le]
  have e1 : tgt off P.length (v.pc + 1) = off + 5 * v.pc + 5 := by
    unfold tgt; rw [Nat.min_eq_left hlt]; omega
  have hb := codeAt_blk br cr P P' off hc v.pc ins hi
  rw [e0]
  have e901 : ∀ k, 3 * k + cr ≠ 901 := fun k => by omega
  -- a branch: `c` is the host condition
  have branch : ∀ (c : Cond) (l : ℕ) (b : Prop) [Decidable b],
      blk br cr (tgt off P.length) (off + 5 * P.length) ins
        = [c.instr (tgt off P.length l)] ++ (List.replicate 4 (Op.nconst 901 0)).map Op.toInstr →
      (c.holds h ↔ b) →
      MatMulTimeLP.step P ω t0 v = (if b then ⟨l, v.R, v.N⟩ else ⟨v.pc + 1, v.R, v.N⟩) →
      c.cost = (if IsRealOp (some ins) then 1 else 0) →
      ∃ (h' : Mem) (t k : ℕ),
        Run P' ⟨off + 5 * v.pc, h.R, h.N⟩ t k
          ⟨tgt off P.length (MatMulTimeLP.step P ω t0 v).pc, h'.R, h'.N⟩ ∧
        Sim br cr h' (MatMulTimeLP.step P ω t0 v).R (MatMulTimeLP.step P ω t0 v).N ∧ Fr br cr h h' ∧
        (∀ (_ : DecidablePred (fun o => IsRealOp o)), k = if IsRealOp (some ins) then 1 else 0) := by
    intro c l b _ hblk hcond hst hcost
    rw [hblk] at hb
    rw [hst]
    have fin : ∀ k : ℕ, k = c.cost → ∀ (_ : DecidablePred (fun o => IsRealOp o)),
        k = if IsRealOp (some ins) then 1 else 0 := by
      intro k hk _
      rw [hk, hcost]; congr
    by_cases hbb : b
    · rw [if_pos hbb]
      have r := run_cond_true c h hb.head (hcond.2 hbb)
      exact ⟨h, 1, c.cost, r, hs, Fr.refl _ _ _, fin _ rfl⟩
    · rw [if_neg hbb]
      have r := run_cond_false c h hb.head (fun x => hbb (hcond.1 x))
      obtain ⟨m', r2, hR', hN'⟩ := run_nops (off + 5 * v.pc + 1) h hb.tail
      have r3 := r.trans r2
      refine ⟨m', 1 + 4, c.cost + 0, ?_, ⟨fun i => by rw [hR']; exact hs.R i,
        fun i => by rw [hN' _ (e901 i)]; exact hs.N i⟩,
        ⟨fun a _ => by rw [hR'], fun a _ x _ => hN' a x⟩, fin _ (Nat.add_zero _)⟩
      change Run P' _ _ _ ⟨tgt off P.length (v.pc + 1), m'.R, m'.N⟩
      rw [e1]
      exact r3
  by_cases hr : ∃ i j l, ins = Instr.rblt i j l
  · obtain ⟨i, j, l, rfl⟩ := hr
    refine branch (.rlt (4 * i + br) (4 * j + br)) l (v.R i < v.R j) rfl ?_
      (by simp [MatMulTimeLP.step, hi]) (by simp [Cond.cost, IsRealOp])
    simp [Cond.holds, hs.R]
  by_cases hn : ∃ i j l, ins = Instr.nblt i j l
  · obtain ⟨i, j, l, rfl⟩ := hn
    refine branch (.nlt (3 * i + cr) (3 * j + cr)) l (v.N i < v.N j) rfl ?_
      (by simp [MatMulTimeLP.step, hi]) (by simp [Cond.cost, IsRealOp])
    simp [Cond.holds, hs.N]
  have h2 : ∀ i j l, ins ≠ Instr.rblt i j l := fun i j l e => hr ⟨i, j, l, e⟩
  have h3 : ∀ i j l, ins ≠ Instr.nblt i j l := fun i j l e => hn ⟨i, j, l, e⟩
  obtain ⟨p1, p2, p3, p4⟩ := sim_ops hbr hcr P ω t0 v ins hi ha h1 h2 h3 h hs
  have hblk : blk br cr (tgt off P.length) (off + 5 * P.length) ins
      = (pad (trOps br cr ins)).map Op.toInstr := by
    cases ins
    case halt => exact absurd rfl h1
    case rblt i j l => exact absurd rfl (h2 i j l)
    case nblt i j l => exact absurd rfl (h3 i j l)
    all_goals rfl
  rw [hblk] at hb
  have r := run_ops _ _ h hb
  rw [pad_length] at r
  refine ⟨effs (pad (trOps br cr ins)) h, 5, costs (pad (trOps br cr ins)), ?_, p2, p3, p4⟩
  rw [p1, e1]
  exact r

theorem sim_run {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) {P : Program} (hP : Admissible P)
    (P' : Program) (off : ℕ) (hc : CodeAt P' off (rcode br cr P off)) {v s : State} {t r : ℕ}
    (hrun : Run P v t r s) (h : Mem) (hs : Sim br cr h v.R v.N) (z : h.N 0 = 0) (o : h.N 1 = 1) :
    ∃ (h' : Mem) (t' : ℕ),
      Run P' ⟨tgt off P.length v.pc, h.R, h.N⟩ t' r ⟨tgt off P.length s.pc, h'.R, h'.N⟩ ∧
      Sim br cr h' s.R s.N ∧ Fr br cr h h' := by
  classical
  induction hrun with
  | refl => exact ⟨h, 0, Run.refl _, hs, Fr.refl _ _ _⟩
  | @snoc s1 s2 t r c _ hh hst hcost ih =>
      obtain ⟨h1, t1, r1, hs1, f1⟩ := ih
      have z1 : h1.N 0 = 0 := by
        rw [f1.N 0 (by decide) (by decide) (fun i => by omega), z]
      have o1 : h1.N 1 = 1 := by
        rw [f1.N 1 (by decide) (by decide) (fun i => by omega), o]
      rcases hi : P[s1.pc]? with _ | ins
      · exact absurd (Or.inl hi) hh
      have hnh : ins ≠ Instr.halt := fun e => hh (Or.inr (by rw [hi, e]))
      obtain ⟨h2, t2, k2, r2, hs2, f2, hk⟩ := sim_step hbr hcr P P' off hc (fun _ => (0, 0)) 0 s1
        ins hi (hP ins (List.mem_of_getElem? hi)) hnh h1 hs1 z1 o1
      rw [hst] at r2 hs2
      have ec : c = k2 := by
        rw [hcost (Classical.decPred _), hk (Classical.decPred _), hi]
      subst ec
      exact ⟨h2, _, r1.trans r2, hs2, f1.trans f2⟩

/-- Relocated code simulates a halting run of `P`. -/
theorem FH_reloc {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) {P : Program} (hP : Admissible P)
    {R : ℕ → ℝ} {N : ℕ → ℕ} {s : State} {t r : ℕ} (hrun : Run P ⟨0, R, N⟩ t r s)
    (hh : IsHalted P s) (h : Mem) (hs : Sim br cr h R N) (z : h.N 0 = 0) (o : h.N 1 = 1) :
    FH (reloc br cr P) h (fun h' => Sim br cr h' s.R s.N ∧ Fr br cr h h') r := by
  intro P' off hc
  have hc' : CodeAt P' off (rcode br cr P off) := hc
  obtain ⟨h', t', r1, hs1, f1⟩ := sim_run hbr hcr hP P' off hc' hrun h hs z o
  have e0 : tgt off P.length 0 = off := by simp [tgt]
  rw [e0] at r1
  rcases hh with hnone | hhalt
  · have hge : P.length ≤ s.pc := List.getElem?_eq_none_iff.1 hnone
    have e : tgt off P.length s.pc = off + (reloc br cr P).size := by
      unfold tgt reloc; rw [Nat.min_eq_right hge]
    rw [e] at r1
    exact ⟨h', _, _, r1, le_rfl, hs1, f1⟩
  · have hlt : s.pc < P.length := (List.getElem?_eq_some_iff.1 hhalt).1
    have e : tgt off P.length s.pc = off + 5 * s.pc := by
      unfold tgt; rw [Nat.min_eq_left hlt.le]
    rw [e] at r1
    have hb := codeAt_blk br cr P P' off hc' s.pc _ hhalt
    have z1 : h'.N 0 = 0 := by rw [f1.N 0 (by decide) (by decide) (fun i => by omega), z]
    have o1 : h'.N 1 = 1 := by rw [f1.N 1 (by decide) (by decide) (fun i => by omega), o]
    have r2 := run_jump h' hb.head (by rw [z1, o1]; exact Nat.one_pos)
    have r3 := r1.trans r2
    rw [Nat.add_zero] at r3
    exact ⟨h', _, _, r3, le_rfl, hs1, f1⟩

/-- Relocated code of a program which halts on `input`: the form used for black boxes. -/
theorem FH_reloc_halts {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) {P : Program}
    (hP : Admissible P) {input : List ℝ} {ω : Tape} {t r : ℕ} (hh : HaltsAt P input ω t)
    (hr : realOps P input ω t ≤ r) (h : Mem)
    (hR : ∀ i, h.R (4 * i + br) = input.getD i 0) (hN : ∀ i, h.N (3 * i + cr) = 0)
    (z : h.N 0 = 0) (o : h.N 1 = 1) :
    FH (reloc br cr P) h (fun h' => (∀ i, h'.R (4 * i + br) = (stateAt P input ω t).R i) ∧
      Fr br cr h h') r := by
  have run := run_of_halts hP hh
  have run' : Run P ⟨0, fun i => input.getD i 0, fun _ => 0⟩ t (realOps P input ω t)
      (stateAt P input ω t) := run
  exact (FH_reloc hbr hcr hP run' hh.1 h ⟨hR, hN⟩ z o).mono (fun h' q => ⟨q.1.R, q.2⟩) hr

end VecBalPoly.Dev.Reloc
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM MatMulTimeLP Finset

/-- Termination in a memory satisfying `Q` with at most `r` counted real operations. -/
def H (S : Stmt) (m : Mem) (Q : Mem → Prop) (r : ℕ) : Prop :=
  ∃ (m' : Mem) (t k : ℕ), Exec S m m' t k ∧ k ≤ r ∧ Q m'

theorem H.mono {S : Stmt} {m : Mem} {Q Q' : Mem → Prop} {r r' : ℕ} (h : H S m Q r)
    (hQ : ∀ m', Q m' → Q' m') (hr : r ≤ r') : H S m Q' r' := by
  obtain ⟨m', t, k, he, hk, hq⟩ := h
  exact ⟨m', t, k, he, hk.trans hr, hQ _ hq⟩

theorem H.skip {m : Mem} {Q : Mem → Prop} {r : ℕ} (h : Q m) : H .skip m Q r :=
  ⟨m, 0, 0, Exec.skip m, Nat.zero_le _, h⟩

theorem H.seq {a b : Stmt} {m : Mem} {M Q : Mem → Prop} {r1 r2 : ℕ}
    (h1 : H a m M r1) (h2 : ∀ m1, M m1 → H b m1 Q r2) : H (.seq a b) m Q (r1 + r2) := by
  obtain ⟨m1, t1, k1, he1, hk1, hm⟩ := h1
  obtain ⟨m2, t2, k2, he2, hk2, hq⟩ := h2 m1 hm
  exact ⟨m2, _, _, Exec.seq he1 he2, by lia, hq⟩

theorem H.block {l : List Op} {m : Mem} {Q : Mem → Prop} (h : Q (effs l m)) :
    H (RAM.block l) m Q (costs l) :=
  ⟨_, _, _, exec_block l m, le_rfl, h⟩

theorem H.ite {c : Cond} {a b : Stmt} {m : Mem} {Q : Mem → Prop} {r : ℕ}
    (ht : c.holds m → H a m Q r)
    (hf : ¬ c.holds m → H b m (fun m' => Q m' ∧ m'.N 0 < m'.N 1) r) :
    H (.ite c a b) m Q (r + c.cost) := by
  by_cases h : c.holds m
  · obtain ⟨m', t, k, he, hk, hq⟩ := ht h
    exact ⟨m', _, _, Exec.iteT h he, by lia, hq⟩
  · obtain ⟨m', t, k, he, hk, hq, hj⟩ := hf h
    exact ⟨m', _, _, Exec.iteF h he hj, by (clear * - hk; omega), hq⟩

theorem H.loop {c : Cond} {body : Stmt} {I : Mem → Prop} {μ : Mem → ℕ} {r : ℕ}
    (hjump : ∀ m, I m → m.N 0 < m.N 1)
    (hbody : ∀ m, I m → c.holds m → H body m (fun m' => I m' ∧ μ m' < μ m) r)
    (m : Mem) (hI : I m) :
    H (.loop c body) m (fun m' => I m' ∧ ¬ c.holds m') (μ m * (r + c.cost) + c.cost) := by
  induction hn : μ m using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    subst hn
    by_cases h : c.holds m
    · obtain ⟨m1, t1, k1, he1, hk1, hI1, hlt⟩ := hbody m hI h
      obtain ⟨m2, t2, k2, he2, hk2, hq⟩ := ih (μ m1) hlt m1 hI1 rfl
      refine ⟨m2, _, _, Exec.loopT h he1 (hjump _ hI1) he2, ?_, hq⟩
      have : (μ m1 + 1) * (r + c.cost) ≤ μ m * (r + c.cost) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · exact ⟨m, _, _, Exec.loopF h (hjump _ hI), by omega, hI, h⟩

/-- Counting loop `for N[c] < N[bnd]`. `J k` is the invariant before iteration `k`; it must not
depend on the counter cell. The body keeps all index cells `≤ c`. -/
theorem H.for_ {c bnd K : ℕ} {body : Stmt} {J : ℕ → Mem → Prop} {r : ℕ}
    (hc : 1 < c) (hb : bnd < c) (m : Mem)
    (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bnd = K)
    (hJset : ∀ k m' v, J k m' → J k (m'.setN c v))
    (hJ : J 0 m)
    (hbody : ∀ k, k < K → ∀ m1 : Mem, J k m1 → m1.N c = k → (∀ x < c, m1.N x = m.N x) →
      H body m1 (fun m2 => J (k + 1) m2 ∧ ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m (fun m' => J K m' ∧ ∀ x < c, m'.N x = m.N x) (K * r) := by
  have hloop : ∀ d k, d + k = K → ∀ m1 : Mem, J k m1 → m1.N c = k → (∀ x < c, m1.N x = m.N x) →
      H (.loop (.nlt c bnd) (.seq body (.op (.nadd c c 1)))) m1
        (fun m' => J K m' ∧ ∀ x < c, m'.N x = m.N x) (d * r) := by
    intro d
    induction d with
    | zero =>
        intro k hk m1 hJ1 hc1 hN
        have e : k = K := by (clear * - hk; omega)
        have hf : ¬ Cond.holds (.nlt c bnd) m1 := by
          simp only [Cond.holds, hc1, hN bnd hb, hK]; (clear * - hk; omega)
        have hj : m1.N 0 < m1.N 1 := by
          rw [hN 0 (by omega), hN 1 hc, h0, h1]; exact Nat.one_pos
        exact ⟨m1, _, _, Exec.loopF hf hj, by simp [Cond.cost], e ▸ hJ1, hN⟩
    | succ d ih =>
        intro k hk m1 hJ1 hc1 hN
        have ht : Cond.holds (.nlt c bnd) m1 := by
          simp only [Cond.holds, hc1, hN bnd hb, hK]; (clear * - hk; omega)
        obtain ⟨m2, t2, k2, he2, hk2, hJ2, hN2⟩ := hbody k (by omega) m1 hJ1 hc1 hN
        set m3 := m2.setN c (k + 1) with hm3
        have e3 : (Op.nadd c c 1).eff m2 = m3 := by
          simp only [Op.eff, hm3, Mem.setN]
          rw [hN2 c le_rfl, hc1, hN2 1 (by omega), hN 1 hc, h1]
        have hb2 : Exec (.seq body (.op (.nadd c c 1))) m1 m3 (t2 + 1) (k2 + 0) :=
          Exec.seq he2 (e3 ▸ Exec.op (.nadd c c 1) m2)
        have hN3 : ∀ x < c, m3.N x = m.N x := by
          intro x hx
          simp only [hm3, Mem.setN, Function.update_of_ne (Nat.ne_of_lt hx)]
          rw [hN2 x hx.le, hN x hx]
        have hc3 : m3.N c = k + 1 := by simp [hm3, Mem.setN]
        have hj : m3.N 0 < m3.N 1 := by
          rw [hN3 0 (by omega), hN3 1 hc, h0, h1]; exact Nat.one_pos
        obtain ⟨m4, t4, k4, he4, hk4, hq⟩ :=
          ih (k + 1) (by (clear * - hk; omega)) m3 (hJset _ _ _ hJ2) hc3 hN3
        refine ⟨m4, _, _, Exec.loopT ht hb2 hj he4, ?_, hq⟩
        simp only [Cond.cost]
        rw [Nat.succ_mul]; (clear * - hk2 hk4; omega)
  set m1 := m.setN c 0 with hm1
  have e1 : (Op.nconst c 0).eff m = m1 := rfl
  have hN1 : ∀ x < c, m1.N x = m.N x := fun x hx => by
    simp [hm1, Mem.setN, Function.update_of_ne (Nat.ne_of_lt hx)]
  obtain ⟨m4, t4, k4, he4, hk4, hq⟩ :=
    hloop K 0 (by (clear * - ; omega)) m1 (hJset _ _ _ hJ) (by simp [hm1, Mem.setN]) hN1
  have h0e : Exec (.op (.nconst c 0)) m m1 1 0 := e1 ▸ Exec.op (.nconst c 0) m
  exact ⟨m4, _, _, Exec.seq h0e he4, by (clear * - hk4; omega), hq⟩

/-! ### Straight-line real code with indexed addresses -/

/-- The address `N[base] + N[i] * N[w] + N[j]`. -/
structure Ad where
  base : ℕ
  i : ℕ
  w : ℕ
  j : ℕ

def Ad.val (a : Ad) (N : ℕ → ℕ) : ℕ := N a.base + N a.i * N a.w + N a.j

def Ad.ok (a : Ad) : Prop := a.base < 100 ∧ a.i < 100 ∧ a.w < 100 ∧ a.j < 100

/-- Micro-instructions. -/
inductive RI where
  | load (reg : ℕ) (a : Ad)
  | store (a : Ad) (reg : ℕ)
  | add (d x y : ℕ)
  | sub (d x y : ℕ)
  | mul (d x y : ℕ)
  | div (d x y : ℕ)
  | const (d : ℕ) (q : ℚ)

noncomputable def RI.sem (N : ℕ → ℕ) (R : ℕ → ℝ) : RI → (ℕ → ℝ)
  | .load reg a => Function.update R reg (R (a.val N))
  | .store a reg => Function.update R (a.val N) (R reg)
  | .add d x y => Function.update R d (R x + R y)
  | .sub d x y => Function.update R d (R x - R y)
  | .mul d x y => Function.update R d (R x * R y)
  | .div d x y => Function.update R d (R x / R y)
  | .const d q => Function.update R d (q : ℝ)

def RI.cost : RI → ℕ
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .div _ _ _ => 1
  | _ => 0

def RI.ok : RI → Prop
  | .load _ a => a.ok
  | .store a _ => a.ok
  | _ => True

/-- `N[100] := address`. -/
def addrS (a : Ad) : Stmt :=
  .seq (mulN 100 a.i a.w 101) (RAM.block [.nadd 100 100 a.base, .nadd 100 100 a.j])

def RI.stmt : RI → Stmt
  | .load reg a => .seq (addrS a) (.op (.rload reg 100))
  | .store a reg => .seq (addrS a) (.op (.rstore 100 reg))
  | .add d x y => .op (.radd d x y)
  | .sub d x y => .op (.rsub d x y)
  | .mul d x y => .op (.rmul d x y)
  | .div d x y => .op (.rdiv d x y)
  | .const d q => .op (.rconst d q)

def code : List RI → Stmt
  | [] => .skip
  | x :: l => .seq x.stmt (code l)

noncomputable def run (N : ℕ → ℕ) (l : List RI) (R : ℕ → ℝ) : ℕ → ℝ :=
  l.foldl (fun R x => x.sem N R) R

def cost (l : List RI) : ℕ := (l.map RI.cost).sum

/-- The real cell which an instruction writes. -/
def RI.dst (N : ℕ → ℕ) : RI → ℕ
  | .load reg _ => reg
  | .store a _ => a.val N
  | .add d _ _ => d
  | .sub d _ _ => d
  | .mul d _ _ => d
  | .div d _ _ => d
  | .const d _ => d

lemma run_cons (N : ℕ → ℕ) (x : RI) (l : List RI) (R : ℕ → ℝ) :
    run N (x :: l) R = run N l (x.sem N R) := rfl

lemma run_nil (N : ℕ → ℕ) (R : ℕ → ℝ) : run N [] R = R := rfl

lemma sem_frame (N : ℕ → ℕ) (x : RI) (R : ℕ → ℝ) (a : ℕ) (h : a ≠ x.dst N) :
    x.sem N R a = R a := by
  cases x <;> exact Function.update_of_ne h _ _

lemma run_frame (N : ℕ → ℕ) (l : List RI) (R : ℕ → ℝ) (a : ℕ) (h : ∀ x ∈ l, a ≠ x.dst N) :
    run N l R a = R a := by
  unfold run
  induction l generalizing R with
  | nil => rfl
  | cons x l ih =>
      rw [List.foldl_cons, ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        sem_frame N x R a (h x (by simp))]

lemma H_addr (a : Ad) (ha : a.ok) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) :
    H (addrS a) m (fun m' => m'.R = m.R ∧ m'.N 100 = a.val m.N ∧ ∀ x < 100, m'.N x = m.N x) 0 := by
  obtain ⟨hb, hi, hw, hj⟩ := ha
  obtain ⟨m1, t, k, he, _, hk, h⟩ := Hoare.mulN (d := 100) (a := a.i) (b := a.w) (c := 101) m
    h0 h1 ⟨by decide, by decide, by lia, by lia, by decide⟩ ⟨by decide, by decide, by lia, by lia⟩
  have h2 : H (RAM.block [.nadd 100 100 a.base, .nadd 100 100 a.j]) m1
      (fun m' => m'.R = m.R ∧ m'.N 100 = a.val m.N ∧ ∀ x < 100, m'.N x = m.N x) 0 := by
    apply H.block
    subst h
    have e1 : a.base ≠ 100 := by (clear * - hb; omega)
    have e2 : a.base ≠ 101 := by (clear * - hb; omega)
    have e3 : a.j ≠ 100 := by (clear * - hj; omega)
    have e4 : a.j ≠ 101 := by (clear * - hj; omega)
    refine ⟨rfl, ?_, fun x hx => ?_⟩
    · simp [effs, Op.eff, Mem.setN, Function.update_apply, e1, e2, e3, e4, Ad.val]
      (clear * - ; omega)
    · have f1 : x ≠ 100 := by (clear * - hx; omega)
      have f2 : x ≠ 101 := by (clear * - hx; omega)
      simp [effs, Op.eff, Mem.setN, Function.update_apply, f1, f2]
  have h3 : H (mulN 100 a.i a.w 101) m (fun m' => m' = m1) 0 :=
    ⟨m1, t, k, he, hk, rfl⟩
  exact H.seq h3 (fun m' e => e ▸ h2)

lemma H_ri (x : RI) (hx : x.ok) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) :
    H x.stmt m (fun m' => m'.R = x.sem m.N m.R ∧ ∀ y < 100, m'.N y = m.N y) x.cost := by
  have simple : ∀ o : Op, (o.eff m).R = x.sem m.N m.R → (o.eff m).N = m.N → o.cost = x.cost →
      H (.op o) m (fun m' => m'.R = x.sem m.N m.R ∧ ∀ y < 100, m'.N y = m.N y) x.cost := by
    intro o hR hN hc
    exact ⟨_, _, _, Exec.op o m, hc.le, hR, fun y _ => by rw [hN]⟩
  cases x with
  | load reg a =>
      have h := H_addr a hx m h0 h1
      refine H.seq (r2 := 0) h (fun m1 ⟨hR, hA, hN⟩ => ?_)
      refine ⟨_, _, _, Exec.op _ m1, le_rfl, ?_, fun y hy => hN y hy⟩
      simp only [Op.eff, RI.sem, hR, hA]
  | store a reg =>
      have h := H_addr a hx m h0 h1
      refine H.seq (r2 := 0) h (fun m1 ⟨hR, hA, hN⟩ => ?_)
      refine ⟨_, _, _, Exec.op _ m1, le_rfl, ?_, fun y hy => hN y hy⟩
      simp only [Op.eff, RI.sem, hR, hA]
  | add d x y => exact simple (.radd d x y) rfl rfl rfl
  | sub d x y => exact simple (.rsub d x y) rfl rfl rfl
  | mul d x y => exact simple (.rmul d x y) rfl rfl rfl
  | div d x y => exact simple (.rdiv d x y) rfl rfl rfl
  | const d q => exact simple (.rconst d q) rfl rfl rfl

lemma Ad_val_congr (a : Ad) (ha : a.ok) (N N' : ℕ → ℕ) (h : ∀ y < 100, N' y = N y) :
    a.val N' = a.val N := by
  unfold Ad.val
  rw [h _ ha.1, h _ ha.2.1, h _ ha.2.2.1, h _ ha.2.2.2]

lemma sem_congr (x : RI) (hx : x.ok) (N N' : ℕ → ℕ) (h : ∀ y < 100, N' y = N y) (R : ℕ → ℝ) :
    x.sem N' R = x.sem N R := by
  cases x <;> simp only [RI.sem]
  all_goals rw [Ad_val_congr _ hx N N' h]

theorem H_code (l : List RI) (hl : ∀ x ∈ l, x.ok) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) :
    H (code l) m (fun m' => m'.R = run m.N l m.R ∧ ∀ y < 100, m'.N y = m.N y) (cost l) := by
  induction l generalizing m with
  | nil => exact H.skip ⟨rfl, fun _ _ => rfl⟩
  | cons x l ih =>
      have hx := hl x (by simp)
      have hl' : ∀ y ∈ l, y.ok := fun y hy => hl y (by simp [hy])
      have e : cost (x :: l) = x.cost + cost l := by simp [cost]
      rw [e]
      refine H.seq (H_ri x hx m h0 h1) (fun m1 ⟨hR, hN⟩ => ?_)
      refine (ih hl' m1 (by rw [hN 0 (by decide), h0]) (by rw [hN 1 (by decide), h1])).mono
        (fun m2 ⟨hR2, hN2⟩ => ⟨?_, fun y hy => by rw [hN2 y hy, hN y hy]⟩) le_rfl
      rw [hR2, hR]
      unfold run
      rw [List.foldl_cons]
      have : ∀ (l : List RI), (∀ y ∈ l, y.ok) → ∀ R,
          l.foldl (fun R x => x.sem m1.N R) R = l.foldl (fun R x => x.sem m.N R) R := by
        intro l
        induction l with
        | nil => intro _ R; rfl
        | cons z l ih2 =>
            intro h R
            rw [List.foldl_cons, List.foldl_cons, sem_congr z (h z (by simp)) m.N m1.N hN]
            exact ih2 (fun y hy => h y (by simp [hy])) _
      exact this l hl' _

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false

/-! Loop rules on the real cells, and recovery of `m`, `n` from the real cells `0`, `1`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P MatMulTimeLP Finset

/-- A counting loop with an invariant on the real cells only. -/
theorem H_forR {c bnd K r : ℕ} {body : Stmt} (J : ℕ → (ℕ → ℝ) → Prop) (hc : 1 < c) (hb : bnd < c)
    (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bnd = K) (hJ : J 0 m.R)
    (hbody : ∀ k, k < K → ∀ m1 : Mem, J k m1.R → m1.N c = k → (∀ x < c, m1.N x = m.N x) →
      H body m1 (fun m2 => J (k + 1) m2.R ∧ ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m (fun m' => J K m'.R ∧ ∀ x < c, m'.N x = m.N x) (K * r) :=
  H.for_ (J := fun k m => J k m.R) hc hb m h0 h1 hK (fun _ _ _ h => h) hJ hbody

/-- Straight-line code, in the form used inside loops. -/
theorem H_codeK {l : List RI} {m : Mem} {Q : Mem → Prop} {c r : ℕ} (hl : ∀ x ∈ l, x.ok)
    (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hr : cost l ≤ r) (hc : c < 100)
    (h : ∀ m' : Mem, m'.R = run m.N l m.R → (∀ y < 100, m'.N y = m.N y) → Q m') :
    H (code l) m Q r :=
  (H_code l hl m h0 h1).mono (fun m' hm => h m' hm.1 hm.2) hr

/-- `for i < K: body`, where iteration `i` rewrites the single cell `t i` to `val i`. -/
theorem H_map1 {c bnd K r : ℕ} {body : Stmt} (t : ℕ → ℕ) (val : ℕ → ℝ) (W : ℕ → Prop)
    (hc : 1 < c) (hb : bnd < c) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bnd = K)
    (tinj : ∀ i < K, ∀ j < K, t i = t j → i = j) (tW : ∀ i < K, ¬ W (t i))
    (hbody : ∀ i, i < K → ∀ m1 : Mem, m1.N c = i → (∀ x < c, m1.N x = m.N x) →
      (∀ a, ¬ W a → (∀ i' < i, a ≠ t i') → m1.R a = m.R a) →
      H body m1 (fun m2 => m2.R (t i) = val i ∧ (∀ a, ¬ W a → a ≠ t i → m2.R a = m1.R a) ∧
        ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m (fun m' => (∀ i < K, m'.R (t i) = val i) ∧
      (∀ a, ¬ W a → (∀ i < K, a ≠ t i) → m'.R a = m.R a) ∧ ∀ x < c, m'.N x = m.N x) (K * r) := by
  refine (H_forR (fun k R => (∀ i < k, R (t i) = val i) ∧
    (∀ a, ¬ W a → (∀ i < k, a ≠ t i) → R a = m.R a)) hc hb m h0 h1 hK
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ (fun k hk m1 hJ hck hN => ?_)).mono
    (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
  obtain ⟨J1, J2⟩ := hJ
  refine (hbody k hk m1 hck hN J2).mono (fun m2 h => ?_) le_rfl
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨⟨fun i hi => ?_, fun a ha hne => ?_⟩, e3⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [e2 _ (tW i (h.trans hk)) (fun e => ?_), J1 i h]
      have := tinj i (h.trans hk) k hk e
      (clear * - hck h this; omega)
    · subst h; exact e1
  · rw [e2 a ha (hne k (Nat.lt_succ_self _))]
    exact J2 a ha (fun i hi => hne i (Nat.lt_succ_of_lt hi))

/-- Two nested loops, iteration `(i, j)` rewriting the single cell `t i j`. -/
theorem H_map2 {ci cj bi bj K L r : ℕ} {body : Stmt} (t : ℕ → ℕ → ℕ) (val : ℕ → ℕ → ℝ)
    (W : ℕ → Prop) (hci : 1 < ci) (hij : ci < cj) (hbi : bi < ci) (hbj : bj < ci) (m : Mem)
    (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bi = K) (hL : m.N bj = L)
    (tinj : ∀ i < K, ∀ j < L, ∀ i' < K, ∀ j' < L, t i j = t i' j' → i = i' ∧ j = j')
    (tW : ∀ i < K, ∀ j < L, ¬ W (t i j))
    (hbody : ∀ i, i < K → ∀ j, j < L → ∀ m1 : Mem, m1.N ci = i → m1.N cj = j →
      (∀ x < ci, m1.N x = m.N x) →
      (∀ a, ¬ W a → (∀ i' < K, ∀ j' < L, (i' < i ∨ (i' = i ∧ j' < j)) → a ≠ t i' j') →
        m1.R a = m.R a) →
      H body m1 (fun m2 => m2.R (t i j) = val i j ∧
        (∀ a, ¬ W a → a ≠ t i j → m2.R a = m1.R a) ∧ ∀ x ≤ cj, m2.N x = m1.N x) r) :
    H (forN ci bi (forN cj bj body)) m (fun m' => (∀ i < K, ∀ j < L, m'.R (t i j) = val i j) ∧
      (∀ a, ¬ W a → (∀ i < K, ∀ j < L, a ≠ t i j) → m'.R a = m.R a) ∧
      ∀ x < ci, m'.N x = m.N x) (K * (L * r)) := by
  refine (H_forR (fun k R => (∀ i < k, ∀ j < L, R (t i j) = val i j) ∧
    (∀ a, ¬ W a → (∀ i < k, ∀ j < L, a ≠ t i j) → R a = m.R a)) hci hbi m h0 h1 hK
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ (fun i hi m1 hJ hck hN => ?_)).mono
    (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
  obtain ⟨J1, J2⟩ := hJ
  have inner := H_map1 (c := cj) (bnd := bj) (K := L) (r := r) (body := body) (t i) (val i) W
    (by omega) (by omega) m1 (by rw [hN 0 (by omega), h0]) (by rw [hN 1 hci, h1])
    (by rw [hN bj hbj, hL]) (fun a ha b hb e => (tinj i hi a ha i hi b hb e).2) (tW i hi)
    (fun j hj m2 hcj hN2 fr => by
      refine hbody i hi j hj m2 (by rw [hN2 ci hij, hck]) hcj
        (fun x hx => by rw [hN2 x (by (clear * - hij hx; omega)), hN x hx]) (fun a ha hne => ?_)
      rw [fr a ha (fun j' hj' => hne i hi j' (hj'.trans hj) (Or.inr ⟨rfl, hj'⟩))]
      exact J2 a ha (fun i' hi' j' hj' => hne i' (hi'.trans hi) j' hj' (Or.inl hi')))
  refine inner.mono (fun m3 h => ?_) le_rfl
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨⟨fun i' hi' j hj => ?_, fun a ha hne => ?_⟩, fun x hx => e3 x (by (clear * - hij hx; omega))⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
    · rw [e2 _ (tW i' (h.trans hi) j hj) (fun j' hj' e => ?_), J1 i' h j hj]
      have := (tinj i' (h.trans hi) j hj i hi j' hj' e).1
      (clear * - hck h this; omega)
    · subst h; exact e1 j hj
  · rw [e2 a ha (fun j hj => hne i (Nat.lt_succ_self _) j hj)]
    exact J2 a ha (fun i' hi' j hj => hne i' (Nat.lt_succ_of_lt hi') j hj)

def decodeA : Stmt :=
  .seq (RAM.block [.nconst 0 0, .nconst 1 1, .radd 0 0 1, .rmul 0 0 0, .radd 0 0 1, .rconst 1 1,
      .nconst 40 0, .nconst 47 0])
    (.seq (.loop (.rlt 1 0) (RAM.block [.radd 1 1 1, .nadd 40 40 1]))
      (RAM.block [.radd 1 1 1, .nadd 40 40 1]))

def decodeB : Stmt :=
  forN 41 40 (.seq (.op (.radd 0 0 0))
    (.ite (.rlt 0 1) (.op (.nadd 47 47 47))
      (RAM.block [.rsub 0 0 1, .nadd 47 47 47, .nadd 47 47 1])))

def decodeC : Stmt :=
  .seq (RAM.block [.nconst 42 0, .nconst 43 1, .nconst 44 1, .nadd 45 47 1])
    (.seq (.loop (.nlt 44 45)
        (.seq (RAM.block [.nadd 42 43 0, .nadd 43 43 1]) (mulN 44 43 43 46)))
      (.seq (mulN 44 42 42 46) (RAM.block [.nsub 3 47 44, .nsub 2 42 3])))

def decode : Stmt := .seq decodeA (.seq decodeB decodeC)

lemma decodeA_spec (f : ℕ) (m0 : Mem) (m n : ℕ) (hR0 : m0.R 0 = m) (hR1 : m0.R 1 = n)
    (hf : f = (m + n) * (m + n) + n) (J0 : ℕ) (hJ0 : f < 2 ^ J0) :
    H decodeA m0 (fun m' => ∃ J, J ≤ J0 + 1 ∧ f < 2 ^ J ∧ m'.R 0 = f ∧ m'.R 1 = 2 ^ J ∧
      m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 40 = J ∧ m'.N 47 = 0 ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) (2 * J0 + 6) := by
  have h1 : H (RAM.block [.nconst 0 0, .nconst 1 1, .radd 0 0 1, .rmul 0 0 0, .radd 0 0 1,
      .rconst 1 1, .nconst 40 0, .nconst 47 0]) m0 (fun m' => m'.R 0 = f ∧ m'.R 1 = 2 ^ 0 ∧
      m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 40 = 0 ∧ m'.N 47 = 0 ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) 3 := by
    apply H.block
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a a0 a1 => ?_⟩
    · simp [Function.update_apply, hR0, hR1, hf]
    · simp
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply, a0, a1]
  refine (H.seq (r2 := 2 * J0 + 3) h1 (fun m1 h => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨a0, a1, z, o, c40, c47, fr⟩ := h
  -- invariant of the doubling loop
  set I : Mem → Prop := fun m' => m'.R 0 = f ∧ m'.R 1 = 2 ^ (m'.N 40) ∧ m'.N 40 ≤ J0 ∧
    m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 47 = 0 ∧ ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a with hI
  have L := H.loop (c := .rlt 1 0) (body := RAM.block [.radd 1 1 1, .nadd 40 40 1]) (I := I)
    (μ := fun m' => J0 - m'.N 40) (r := 1)
    (fun m' h => by rw [h.2.2.2.1, h.2.2.2.2.1]; exact Nat.one_pos)
    (fun m2 h hc => by
      obtain ⟨b0, b1, bJ, bz, bo, b41, bfr⟩ := h
      have hlt : m2.N 40 < J0 := by
        simp only [Cond.holds, b0, b1] at hc
        have : 2 ^ m2.N 40 < f := by exact_mod_cast hc
        exact (Nat.pow_lt_pow_iff_right one_lt_two).1 (this.trans hJ0)
      apply H.block
      simp only [effs, List.foldl, Op.eff, hI]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun a x y => ?_⟩, ?_⟩
      · simp [Function.update_apply, b0]
      · simp [Function.update_apply, b1, bo, pow_succ, mul_two]
      · simp [Function.update_apply, bo]; omega
      · simp [Function.update_apply, bz]
      · simp [Function.update_apply, bo]
      · simp [Function.update_apply, b41]
      · simp [Function.update_apply, y, bfr a x y]
      · simp [Function.update_apply, bo]; (clear * - hlt; omega))
    m1 ⟨a0, by rw [a1, c40], by (clear * - c40; omega), z, o, c47, fr⟩
  refine (H.seq (r2 := 1) L (fun m2 h2 => ?_)).mono (fun _ h => h) (by
    simp only [Cond.cost, c40, Nat.sub_zero]; omega)
  obtain ⟨⟨b0, b1, bJ, bz, bo, b41, bfr⟩, hc⟩ := h2
  have hfle : f ≤ 2 ^ m2.N 40 := by
    simp only [Cond.holds, b0, b1, not_lt] at hc
    exact_mod_cast hc
  apply H.block
  simp only [effs, List.foldl, Op.eff]
  refine ⟨m2.N 40 + 1, by (clear * - bJ; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a x y => ?_⟩
  · refine lt_of_le_of_lt hfle (Nat.pow_lt_pow_right one_lt_two (by (clear * - ; omega)))
  · simp [Function.update_apply, b0]
  · simp [Function.update_apply, b1, pow_succ, mul_two]
  · simp [Function.update_apply, bz]
  · simp [Function.update_apply, bo]
  · simp [Function.update_apply, bo]
  · simp [Function.update_apply, b41]
  · simp [Function.update_apply, y, bfr a x y]

lemma decodeB_spec (f J : ℕ) (m0 : Mem) (hf : f < 2 ^ J) (h0 : m0.R 0 = f) (h1 : m0.R 1 = 2 ^ J)
    (z : m0.N 0 = 0) (o : m0.N 1 = 1) (c40 : m0.N 40 = J) (c47 : m0.N 47 = 0) :
    H decodeB m0 (fun m' => m'.N 47 = f ∧ m'.N 0 = 0 ∧ m'.N 1 = 1 ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) (J * 3) := by
  set I : ℕ → Mem → Prop := fun i m' => (∃ s : ℕ, m'.R 0 = s ∧ s < 2 ^ J ∧
      m'.N 47 * 2 ^ J + s = f * 2 ^ i) ∧ m'.R 1 = 2 ^ J ∧
    ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a with hI
  have L := H.for_ (c := 41) (bnd := 40) (K := J) (body := .seq (.op (.radd 0 0 0))
      (.ite (.rlt 0 1) (.op (.nadd 47 47 47))
        (RAM.block [.rsub 0 0 1, .nadd 47 47 47, .nadd 47 47 1]))) (J := I) (r := 3)
    (by decide) (by decide) m0 z o c40
    (fun i m' v h => by
      obtain ⟨⟨s, a, b, c⟩, d, e⟩ := h
      exact ⟨⟨s, a, b, by simpa [Mem.setN, Function.update_apply] using c⟩, d, e⟩)
    ⟨⟨f, h0, hf, by rw [c47]; simp⟩, h1, fun _ _ _ => rfl⟩
    (fun i hi m1 h hc hN => by
      obtain ⟨⟨s, b0, bs, bv⟩, b1, bfr⟩ := h
      have a : H (.op (.radd 0 0 0)) m1 (fun m2 => m2 = ⟨Function.update m1.R 0 (m1.R 0 + m1.R 0),
          m1.N⟩) 1 := ⟨_, _, _, Exec.op _ m1, le_rfl, rfl⟩
      refine (H.seq (r2 := 2) a (fun m2 e => ?_)).mono (fun _ h => h) (by decide)
      subst e
      have o1 : m1.N 1 = 1 := by rw [hN 1 (by decide), o]
      have z1 : m1.N 0 = 0 := by rw [hN 0 (by decide), z]
      have e0 : (Function.update m1.R 0 (m1.R 0 + m1.R 0)) 0 = ((2 * s : ℕ) : ℝ) := by
        simp [b0]; ring
      have e1 : (Function.update m1.R 0 (m1.R 0 + m1.R 0)) 1 = 2 ^ J := by
        simp [Function.update_apply, b1]
      have hrec : f * 2 ^ (i + 1) = (m1.N 47 + m1.N 47) * 2 ^ J + 2 * s := by
        rw [pow_succ, ← mul_assoc, ← bv]; ring
      refine (H.ite (r := 1) ?_ ?_).mono (fun _ h => h) (by simp [Cond.cost])
      · intro hlt
        simp only [Cond.holds, e0, e1] at hlt
        have hlt' : 2 * s < 2 ^ J := by exact_mod_cast hlt
        refine ⟨_, _, _, Exec.op _ _, Nat.zero_le _, ?_⟩
        simp only [Op.eff, hI]
        refine ⟨⟨⟨2 * s, e0, hlt', ?_⟩, e1, fun a x y => ?_⟩, fun x hx => ?_⟩
        · have e41 : (Function.update (Function.update m1.N 47 (m1.N 47 + m1.N 47)) 41 (i + 1)) 47
              = m1.N 47 + m1.N 47 := by simp [Function.update_apply]
          change (Function.update (Function.update m1.N 47 (m1.N 47 + m1.N 47)) 41 (i + 1)) 47
            * 2 ^ J + 2 * s = f * 2 ^ (i + 1)
          rw [e41, hrec]
        · simp [Function.update_apply, x, bfr a x y]
        · simp [Function.update_apply, show x ≠ 47 by (clear * - hx; omega)]
      · intro hnlt
        simp only [Cond.holds, e0, e1, not_lt] at hnlt
        have hge : 2 ^ J ≤ 2 * s := by exact_mod_cast hnlt
        refine (H.block (Q := fun m' => (I (i + 1) (m'.setN 41 (i + 1)) ∧
            ∀ x ≤ 41, m'.N x = m1.N x) ∧ m'.N 0 < m'.N 1) ?_).mono (fun _ h => h)
          (by simp [costs, Op.cost])
        simp only [effs, List.foldl, Op.eff, hI, Mem.setN]
        refine ⟨⟨⟨⟨2 * s - 2 ^ J, ?_, by (clear * - bs bv hge; omega), ?_⟩, ?_, fun a x y => ?_⟩, fun x hx => ?_⟩, ?_⟩
        · rw [Function.update_self, e0, e1, Nat.cast_sub hge]; push_cast; ring
        · have : (Function.update (Function.update m1.N 47 (m1.N 47 + m1.N 47)) 47
              (Function.update m1.N 47 (m1.N 47 + m1.N 47) 47
                + Function.update m1.N 47 (m1.N 47 + m1.N 47) 1)) 47
              = m1.N 47 + m1.N 47 + 1 := by
            simp [Function.update_apply, o1]
          have e2 : (m1.N 47 + m1.N 47 + 1) * 2 ^ J = (m1.N 47 + m1.N 47) * 2 ^ J + 2 ^ J := by ring
          rw [Function.update_of_ne (by decide : (47 : ℕ) ≠ 41), this, hrec, e2]; (clear * - bv hge e2; omega)
        · rw [Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), e1]
        · simp [Function.update_apply, x, bfr a x y]
        · simp [Function.update_apply, show x ≠ 47 by omega]
        · simp [Function.update_apply, z1, o1])
  refine L.mono (fun m' h => ?_) le_rfl
  obtain ⟨⟨⟨s, b0, bs, bv⟩, b1, bfr⟩, hN⟩ := h
  have hs : s = 0 ∧ m'.N 47 = f := by
    rcases lt_trichotomy (m'.N 47) f with h | h | h
    · have : (m'.N 47 + 1) * 2 ^ J ≤ f * 2 ^ J := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this
      (clear * - bs bv this; omega)
    · rw [h] at bv; (clear * - bv h; omega)
    · have : (f + 1) * 2 ^ J ≤ m'.N 47 * 2 ^ J := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this
      have : 0 < 2 ^ J := pow_pos two_pos _
      omega
  exact ⟨hs.2, by rw [hN 0 (by decide), z], by rw [hN 1 (by decide), o], bfr⟩

lemma decodeC_spec (m n : ℕ) (hn : 1 ≤ n) (m0 : Mem)
    (z : m0.N 0 = 0) (o : m0.N 1 = 1) (c47 : m0.N 47 = (m + n) * (m + n) + n) :
    H decodeC m0 (fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 2 = m ∧ m'.N 3 = n ∧ m'.R = m0.R) 0 := by
  set s := m + n with hs
  set f := s * s + n with hf
  have hfs : f < (s + 1) * (s + 1) := by
    have : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    lia
  have h1 : H (RAM.block [.nconst 42 0, .nconst 43 1, .nconst 44 1, .nadd 45 47 1]) m0
      (fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 47 = f ∧ m'.N 42 = 0 ∧ m'.N 43 = 1 ∧
        m'.N 44 = 1 ∧ m'.N 45 = f + 1 ∧ m'.R = m0.R) 0 := by
    apply H.block
    simp [effs, Op.eff, Function.update_apply, z, o, c47]
  refine (H.seq (r2 := 0) h1 (fun m1 h => ?_)).mono (fun _ h => h) (by decide)
  set I : Mem → Prop := fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 47 = f ∧
    m'.N 43 = m'.N 42 + 1 ∧ m'.N 44 = (m'.N 42 + 1) * (m'.N 42 + 1) ∧ m'.N 45 = f + 1 ∧
    m'.N 42 * m'.N 42 ≤ f ∧ m'.R = m0.R with hI
  have hI1 : I m1 := by
    obtain ⟨a, b, c, d, e, g, h', i⟩ := h
    exact ⟨a, b, c, by rw [d, e], by rw [d, g], h', by rw [d]; exact Nat.zero_le _, i⟩
  have L := H.loop (c := .nlt 44 45)
    (body := .seq (RAM.block [.nadd 42 43 0, .nadd 43 43 1]) (mulN 44 43 43 46)) (I := I)
    (μ := fun m' => s - m'.N 42) (r := 0)
    (fun m' h => by rw [h.1, h.2.1]; exact Nat.one_pos)
    (fun m2 h hc => by
      obtain ⟨a, b, c, d, e, g, hle, i⟩ := h
      have hsq : (m2.N 42 + 1) * (m2.N 42 + 1) ≤ f := by
        simp only [Cond.holds, e, g] at hc; lia
      have hlt : m2.N 42 < s := by
        by_contra hcon
        have : (s + 1) * (s + 1) ≤ (m2.N 42 + 1) * (m2.N 42 + 1) :=
          Nat.mul_le_mul (by (clear * - c47 h c g hcon; omega)) (by (clear * - c47 h c g hcon; omega))
        lia
      have k1 : H (RAM.block [.nadd 42 43 0, .nadd 43 43 1]) m2 (fun m3 => m3.N 0 = 0 ∧
          m3.N 1 = 1 ∧ m3.N 47 = f ∧ m3.N 42 = m2.N 42 + 1 ∧ m3.N 43 = m2.N 42 + 2 ∧
          m3.N 45 = f + 1 ∧ m3.R = m0.R) 0 := by
        apply H.block
        simp [effs, Op.eff, Function.update_apply, a, b, c, d, g, i]
      refine (H.seq (r2 := 0) k1 (fun m3 h3 => ?_)).mono (fun _ h => h) (by decide)
      obtain ⟨a3, b3, c3, d3, e3, g3, i3⟩ := h3
      obtain ⟨m4, t, k, he, _, hk, h4⟩ := Hoare.mulN (d := 44) (a := 43) (b := 43) (c := 46) m3
        a3 b3 (by decide) (by decide)
      refine ⟨m4, t, k, he, hk, ?_⟩
      have hN : ∀ x, x ≠ 44 → x ≠ 46 → m4.N x = m3.N x := fun x x1 x2 => by
        rw [h4]; simp [Mem.setN, Function.update_apply, x1, x2]
      have h44 : m4.N 44 = (m2.N 42 + 2) * (m2.N 42 + 2) := by
        rw [h4]; simp [Mem.setN, Function.update_apply, e3]
      have hR4 : m4.R = m3.R := by rw [h4]; rfl
      have e42 : m4.N 42 = m2.N 42 + 1 := by rw [hN 42 (by decide) (by decide), d3]
      refine ⟨⟨by rw [hN 0 (by decide) (by decide), a3], by rw [hN 1 (by decide) (by decide), b3],
        by rw [hN 47 (by decide) (by decide), c3],
        by rw [hN 43 (by decide) (by decide), e3, e42], by rw [h44, e42],
        by rw [hN 45 (by decide) (by decide), g3], by rw [e42]; exact hsq, by rw [hR4, i3]⟩, ?_⟩
      rw [e42]; lia)
    m1 hI1
  refine (H.seq (r2 := 0) L (fun m2 h2 => ?_)).mono (fun _ h => h) (by simp [Cond.cost])
  obtain ⟨⟨a, b, c, d, e, g, hle, i⟩, hc⟩ := h2
  have hgt : f < (m2.N 42 + 1) * (m2.N 42 + 1) := by
    simp only [Cond.holds, e, g, not_lt] at hc; lia
  have hs2 : m2.N 42 = s := by
    have h1 : m2.N 42 < s + 1 := by
      by_contra hcon
      have : (s + 1) * (s + 1) ≤ m2.N 42 * m2.N 42 := Nat.mul_le_mul (by (clear * - c47 h c g hcon; omega)) (by (clear * - c47 h c g hcon; omega))
      lia
    have h2 : s < m2.N 42 + 1 := by
      by_contra hcon
      have : (m2.N 42 + 1) * (m2.N 42 + 1) ≤ s * s := Nat.mul_le_mul (by (clear * - c47 h c g hcon; omega)) (by (clear * - c47 h c g hcon; omega))
      lia
    (clear * - c47 h c g h1 h2; omega)
  obtain ⟨m3, t, k, he, _, hk, h3⟩ := Hoare.mulN (d := 44) (a := 42) (b := 42) (c := 46) m2
    a b (by decide) (by decide)
  have k1 : H (mulN 44 42 42 46) m2 (fun m' => m' = m3) 0 := ⟨m3, t, k, he, hk, rfl⟩
  refine (H.seq (r2 := 0) k1 (fun m' e' => ?_)).mono (fun _ h => h) (by decide)
  subst e'
  apply H.block
  have hN : ∀ x, x ≠ 44 → x ≠ 46 → m'.N x = m2.N x := fun x x1 x2 => by
    rw [h3]; simp [Mem.setN, Function.update_apply, x1, x2]
  have h44 : m'.N 44 = s * s := by
    rw [h3]; simp [Mem.setN, Function.update_apply, hs2]
  have hR : m'.R = m2.R := by rw [h3]; rfl
  have n41 : m'.N 47 = f := by rw [hN 47 (by decide) (by decide), c]
  have n42 : m'.N 42 = s := by rw [hN 42 (by decide) (by decide), hs2]
  have n0 : m'.N 0 = 0 := by rw [hN 0 (by decide) (by decide), a]
  have n1 : m'.N 1 = 1 := by rw [hN 1 (by decide) (by decide), b]
  simp only [effs, List.foldl, Op.eff]
  refine ⟨?_, ?_, ?_, ?_, by rw [hR, i]⟩
  · simp [Function.update_apply, n0]
  · simp [Function.update_apply, n1]
  · simp [Function.update_apply, n41, n42, h44]; lia
  · simp [Function.update_apply, n41, h44]; lia

lemma decode_spec (m n : ℕ) (hn : 1 ≤ n) (m0 : Mem) (hR0 : m0.R 0 = m)
    (hR1 : m0.R 1 = n) :
    H decode m0 (fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 2 = m ∧ m'.N 3 = n ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) (10 * (m + n) + 30) := by
  set f := (m + n) * (m + n) + n with hf
  set J0 := 2 * (m + n) + 2 with hJ0
  have hfJ : f < 2 ^ J0 := by
    have h1 : m + n + 1 ≤ 2 ^ (m + n + 1) := (Nat.lt_two_pow_self).le
    have h2 : (m + n + 1) * (m + n + 1) ≤ 2 ^ (m + n + 1) * 2 ^ (m + n + 1) := Nat.mul_le_mul h1 h1
    rw [← pow_add] at h2
    have e : m + n + 1 + (m + n + 1) = J0 := by lia
    rw [e] at h2
    have : (m + n + 1) * (m + n + 1) = (m + n) * (m + n) + 2 * (m + n) + 1 := by ring
    omega
  have A := decodeA_spec f m0 m n hR0 hR1 hf J0 hfJ
  refine (H.seq (r2 := (J0 + 1) * 3 + 0) A (fun m1 h => ?_)).mono (fun _ h => h) (by lia)
  obtain ⟨J, hJ, hfl, a0, a1, z, o, c40, c47, fr⟩ := h
  have B := decodeB_spec f J m1 hfl a0 a1 z o c40 c47
  refine H.seq (B.mono (fun _ h => h) (Nat.mul_le_mul_right _ hJ)) (fun m2 h2 => ?_)
  obtain ⟨d47, z2, o2, fr2⟩ := h2
  refine (decodeC_spec m n hn m2 z2 o2 d47).mono (fun m3 h3 => ?_) le_rfl
  obtain ⟨z3, o3, a, b, e⟩ := h3
  exact ⟨z3, o3, a, b, fun x x0 x1 => by rw [e, fr2 x x0 x1, fr x x0 x1]⟩


end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.Static

open Matrix VecBalPoly

variable {m n : ℕ}

/-! ### Generic facts on quadratic forms restricted to a coordinate set -/

/-- unit vectors supported on `V` -/
def sph (V : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {v | (∀ j, j ∉ V → v j = 0) ∧ ∑ j, v j ^ 2 = 1}

lemma isCompact_sph (V : Finset (Fin n)) : IsCompact (sph V) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : sph V = (⋂ j, ⋂ _ : j ∉ V, {v : Fin n → ℝ | v j = 0}) ∩
        {v | ∑ j, v j ^ 2 = 1} := by
      ext v; simp [sph]
    rw [this]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply j) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : v j ^ 2 ≤ 1 := by
      rw [← hv.2]
      exact Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)
    rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).1 h1

lemma single_mem_sph {V : Finset (Fin n)} {j : Fin n} (hj : j ∈ V) :
    (Pi.single j 1 : Fin n → ℝ) ∈ sph V := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Pi.single_eq_of_ne]; rintro rfl; exact hk hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp

lemma quad_smul (Q : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (z : Fin n → ℝ) :
    (a • z) ⬝ᵥ (Q *ᵥ (a • z)) = a ^ 2 * (z ⬝ᵥ (Q *ᵥ z)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- If `vᵀQv ≤ c` on the unit sphere of `V`, then `zᵀQz ≤ c‖z‖²` on all vectors supported on `V`. -/
lemma quad_le_of_sph (Q : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (c : ℝ)
    (h : ∀ v ∈ sph V, v ⬝ᵥ (Q *ᵥ v) ≤ c) (z : Fin n → ℝ) (hz : ∀ j, j ∉ V → z j = 0) :
    z ⬝ᵥ (Q *ᵥ z) ≤ c * ∑ j, z j ^ 2 := by
  set S := ∑ j, z j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | hpos
  · have : z = 0 := by
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z k))).1
        (hS ▸ h0.symm) j (Finset.mem_univ j)
      simpa using this
    rw [this, ← h0]; simp
  · set a := (Real.sqrt S)⁻¹ with ha
    have ha2 : a ^ 2 = S⁻¹ := by rw [ha, inv_pow, Real.sq_sqrt hS0]
    have hmem : a • z ∈ sph V := by
      refine ⟨fun j hj => by simp [hz j hj], ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, ← hS, ha2, inv_mul_cancel₀ hpos.ne']
    have := h _ hmem
    rw [quad_smul, ha2, inv_mul_le_iff₀ hpos] at this
    linarith [mul_comm S c]

lemma dot_quad (Q : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) = ∑ j, ∑ k, x j * (Q j k * y k) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]

/-- A form with nonnegative entries on `V × V` has a nonnegative maximiser on the unit sphere. -/
lemma exists_max_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (hV : V.Nonempty)
    (hQ : ∀ j ∈ V, ∀ k ∈ V, 0 ≤ Q j k) :
    ∃ v ∈ sph V, (∀ j, 0 ≤ v j) ∧
      ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ (Q *ᵥ z) ≤ (v ⬝ᵥ (Q *ᵥ v)) * ∑ j, z j ^ 2 := by
  obtain ⟨j0, hj0⟩ := hV
  have hcont : Continuous fun v : Fin n → ℝ => v ⬝ᵥ (Q *ᵥ v) := by
    simp only [dot_quad]; fun_prop
  obtain ⟨v, hv, hmax⟩ := (isCompact_sph V).exists_isMaxOn ⟨_, single_mem_sph hj0⟩
    hcont.continuousOn
  set a : Fin n → ℝ := fun j => |v j| with ha
  have hamem : a ∈ sph V := by
    refine ⟨fun j hj => by simp [ha, hv.1 j hj], ?_⟩
    simp only [ha, sq_abs]; exact hv.2
  have hle : v ⬝ᵥ (Q *ᵥ v) ≤ a ⬝ᵥ (Q *ᵥ a) := by
    rw [dot_quad, dot_quad]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    by_cases hj : j ∈ V
    · by_cases hk : k ∈ V
      · have h1 : v j * v k ≤ a j * a k := by
          simp only [ha, ← abs_mul]; exact le_abs_self _
        have := mul_le_mul_of_nonneg_left h1 (hQ j hj k hk)
        nlinarith
      · simp [ha, hv.1 k hk]
    · simp [ha, hv.1 j hj]
  refine ⟨a, hamem, fun j => abs_nonneg _, fun z hz => ?_⟩
  exact quad_le_of_sph Q V _ (fun w hw => le_trans (hmax hw) hle) z hz

/-- A maximiser of the Rayleigh quotient of a symmetric form is an eigenvector on `V`. -/
lemma eigen_of_max (Q : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ j k, Q j k = Q k j)
    (V : Finset (Fin n)) (v : Fin n → ℝ) (hv : v ∈ sph V) (c : ℝ) (hc : v ⬝ᵥ (Q *ᵥ v) = c)
    (hmax : ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ (Q *ᵥ z) ≤ c * ∑ j, z j ^ 2) :
    ∀ j ∈ V, (Q *ᵥ v) j = c * v j := by
  intro j hj
  set u : Fin n → ℝ := Pi.single j 1 with hu
  have humem := single_mem_sph hj
  have h1 : u ⬝ᵥ (Q *ᵥ v) = (Q *ᵥ v) j := by simp [hu]
  have h2 : v ⬝ᵥ (Q *ᵥ u) = (Q *ᵥ v) j := by
    rw [dotProduct_mulVec]
    have : v ᵥ* Q = Q *ᵥ v := by
      funext k
      simp only [vecMul, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => by rw [hsym l k, mul_comm]
    rw [this]; simp [hu]
  have h3 : ∑ k, v k * u k = v j := by
    change v ⬝ᵥ u = v j
    simp [hu]
  set a := (Q *ᵥ v) j - c * v j with ha
  set b := u ⬝ᵥ (Q *ᵥ u) - c with hb
  have key : ∀ t : ℝ, 2 * t * a + t ^ 2 * b ≤ 0 := by
    intro t
    have hz : ∀ k, k ∉ V → (v + t • u) k = 0 := fun k hk => by
      have := humem.1 k hk
      simp [hv.1 k hk, hu, this]
    have := hmax _ hz
    have hL : (v + t • u) ⬝ᵥ (Q *ᵥ (v + t • u)) =
        c + 2 * t * (Q *ᵥ v) j + t ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) := by
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h1, h2, hc]
      ring
    have hR : ∑ k, (v + t • u) k ^ 2 = 1 + 2 * t * v j + t ^ 2 := by
      have : ∀ k, (v + t • u) k ^ 2 = v k ^ 2 + 2 * t * (v k * u k) + t ^ 2 * u k ^ 2 := by
        intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h3, hv.2, hu, humem.2, mul_one]
    rw [hL, hR] at this
    rw [ha, hb]; nlinarith
  have ha0 : a = 0 := by
    set d := |b| + 1 with hd
    have hdpos : 0 < d := by positivity
    have := key (a / d)
    have e : 2 * (a / d) * a + (a / d) ^ 2 * b = a ^ 2 * (2 * d + b) / d ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity), zero_mul] at this
    have h4 : 0 < 2 * d + b := by
      have := neg_abs_le b
      have := abs_nonneg b
      rw [hd]; linarith
    have h5 : a ^ 2 ≤ 0 := by
      by_contra h
      push Not at h
      exact absurd this (not_le.2 (mul_pos h h4))
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
  linarith

/-! ### The matrix `M` -/

open Classical in
/-- medium rows -/
noncomputable def med (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => IsMedium A st i)

open Classical in
/-- large rows -/
noncomputable def lar (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => IsLarge A st i)

lemma p_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : Fin n) :
    0 ≤ p A st i j := sq_nonneg _

lemma w_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    0 ≤ w A st i σ := by
  unfold w
  have : 0 ≤ st.r i ^ 4 := by positivity
  unfold K
  positivity

lemma eta_nonneg (k : ℕ) : 0 ≤ eta k := by unfold eta K; positivity

lemma eta_pos_of (V : Finset (Fin n)) (hV : V.Nonempty) : 0 < eta n := by
  obtain ⟨j, _⟩ := hV
  have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  unfold eta K; positivity

lemma W_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    W A st j k = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i j * p A st i k) := by
  unfold W med
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma B_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    B A st j k = (1 / K) * ∑ i ∈ lar A st, if j = k then p A st i j else 0 := by
  unfold B lar
  simp only [Matrix.smul_apply, Matrix.sum_apply, diagonal_apply, smul_eq_mul]

lemma M_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    M A st j k = (W A st + B A st) j k + eta n * (oneV st j * oneV st k) := by
  unfold M
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma N_symm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    (W A st + B A st) j k = (W A st + B A st) k j := by
  simp only [Matrix.add_apply, W_apply, B_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j = k
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

lemma M_symm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    M A st j k = M A st k j := by
  rw [M_apply, M_apply, N_symm, mul_comm (oneV st j)]

lemma N_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    0 ≤ (W A st + B A st) j k := by
  simp only [Matrix.add_apply, W_apply, B_apply]
  refine add_nonneg ?_ (mul_nonneg (by unfold K; norm_num) ?_)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
      mul_nonneg (w_nonneg ..) (mul_nonneg (p_nonneg ..) (p_nonneg ..))
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    exacts [p_nonneg .., le_rfl]

lemma eta_le_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) {j k : Fin n} (hj : j ∈ st.V)
    (hk : k ∈ st.V) : eta n ≤ M A st j k := by
  rw [M_apply]
  have := N_nonneg A st j k
  simp only [oneV, if_pos hj, if_pos hk, mul_one]
  linarith

lemma dot_vecMulVec (a x : Fin n → ℝ) : x ⬝ᵥ (vecMulVec a a *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
  have : vecMulVec a a *ᵥ x = (a ⬝ᵥ x) • a := by
    funext j
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring

lemma quad_W (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (W A st *ᵥ x) = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i ⬝ᵥ x) ^ 2 := by
  unfold W med
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dot_vecMulVec]

lemma quad_B (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (B A st *ᵥ x) = (1 / K) * ∑ i ∈ lar A st, ∑ j, p A st i j * x j ^ 2 := by
  unfold B lar
  simp only [smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma quad_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (M A st *ᵥ x) =
      x ⬝ᵥ ((W A st + B A st) *ᵥ x) + eta n * (oneV st ⬝ᵥ x) ^ 2 := by
  unfold M
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, dot_vecMulVec, smul_eq_mul]

lemma quad_W_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (W A st *ᵥ x) := by
  rw [quad_W]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
    mul_nonneg (w_nonneg ..) (sq_nonneg _)

lemma quad_B_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (B A st *ᵥ x) := by
  rw [quad_B]
  refine mul_nonneg (by unfold K; norm_num) ?_
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (p_nonneg ..) (sq_nonneg _)

lemma quad_M_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (M A st *ᵥ x) := by
  rw [quad_M, add_mulVec, dotProduct_add]
  have := quad_W_nonneg A st x
  have := quad_B_nonneg A st x
  have := mul_nonneg (eta_nonneg n) (sq_nonneg (oneV st ⬝ᵥ x))
  linarith

/-! ### `L` as the largest Rayleigh value -/

/-- `L` is attained at a nonnegative unit vector and bounds the Rayleigh quotient. -/
theorem exists_L_max (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ v ∈ sph st.V, (∀ j, 0 ≤ v j) ∧ v ⬝ᵥ (M A st *ᵥ v) = L A st ∧
      ∀ z : Fin n → ℝ, (∀ j, j ∉ st.V → z j = 0) →
        z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := by
  obtain ⟨v, hv, hv0, hmax⟩ := exists_max_nonneg (M A st) st.V hV
    (fun j hj k hk => le_trans (eta_nonneg n) (eta_le_M A st hj hk))
  have hL : L A st = v ⬝ᵥ (M A st *ᵥ v) := by
    unfold L
    rw [if_neg hV.ne_empty]
    refine IsGreatest.csSup_eq ⟨⟨v, hv.1, hv.2, rfl⟩, ?_⟩
    rintro ρ ⟨z, hz, hz1, rfl⟩
    have := hmax z hz
    rwa [hz1, mul_one] at this
  rw [hL]
  exact ⟨v, hv, hv0, rfl, hmax⟩

/-- Every vector supported on `V` has `zᵀMz ≤ L‖z‖²` (no nonemptiness needed). -/
theorem quad_le_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : Fin n → ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) : z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · have : z = 0 := funext fun j => hz j (by simp [h])
    simp [this]
  · obtain ⟨_, _, _, _, hmax⟩ := exists_L_max A st h
    exact hmax z hz

lemma L_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : 0 ≤ L A st := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · simp [L, h]
  · obtain ⟨v, _, _, hv, _⟩ := exists_L_max A st h
    rw [← hv]; exact quad_M_nonneg ..

/-- The top eigenvector of Lemma 4.3: strictly positive on `V`. -/
theorem exists_top (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ v : Fin n → ℝ, (∀ j, j ∉ st.V → v j = 0) ∧ ∑ j, v j ^ 2 = 1 ∧
      (∀ j ∈ st.V, 0 < v j) ∧ (∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j) := by
  obtain ⟨v, hv, hv0, hval, hmax⟩ := exists_L_max A st hV
  have heig := eigen_of_max (M A st) (M_symm A st) st.V v hv (L A st) hval hmax
  have heta := eta_pos_of st.V hV
  have hex : ∃ k ∈ st.V, 0 < v k := by
    by_contra h
    push Not at h
    have : ∀ k, v k = 0 := fun k => by
      by_cases hk : k ∈ st.V
      · exact le_antisymm (h k hk) (hv0 k)
      · exact hv.1 k hk
    have h1 := hv.2
    simp [this] at h1
  obtain ⟨k0, hk0, hpos⟩ := hex
  refine ⟨v, hv.1, hv.2, fun j hj => ?_, heig⟩
  have h1 : 0 < (M A st *ᵥ v) j := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
    · by_cases hk : k ∈ st.V
      · exact mul_nonneg (le_trans heta.le (eta_le_M A st hj hk)) (hv0 k)
      · simp [hv.1 k hk]
    · exact mul_pos (lt_of_lt_of_le heta (eta_le_M A st hj hk0)) hpos
  rw [heig j hj] at h1
  exact pos_of_mul_pos_right h1 (L_nonneg A st)

lemma dot_eig_supp (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v z : Fin n → ℝ) (c : ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = c * v j) :
    z ⬝ᵥ (M A st *ᵥ v) = c * (z ⬝ᵥ v) := by
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ st.V
  · rw [hv j hj]; ring
  · simp [hz j hj]

lemma dot_M_comm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x y : Fin n → ℝ) :
    x ⬝ᵥ (M A st *ᵥ y) = y ⬝ᵥ (M A st *ᵥ x) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  congr 1
  funext k
  simp only [vecMul, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => by rw [M_symm A st l k, mul_comm]

/-- Any eigenvalue (on `V`) with an eigenvector strictly positive on `V` equals `L`. -/
theorem eq_L_of_pos_eigen (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (c : ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hpos : ∀ j ∈ st.V, 0 < v j)
    (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = c * v j) : c = L A st := by
  obtain ⟨t, hts, _, htpos, hteig⟩ := exists_top A st hV
  have h1 := dot_eig_supp A st v t c hts hv
  have h2 := dot_eig_supp A st t v (L A st) hs hteig
  rw [dot_M_comm, h2, dotProduct_comm v t] at h1
  have h3 : 0 < t ⬝ᵥ v := by
    obtain ⟨j0, hj0⟩ := hV
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j0, Finset.mem_univ _, mul_pos (htpos _ hj0) (hpos _ hj0)⟩
    by_cases hk : k ∈ st.V
    · exact (mul_pos (htpos _ hk) (hpos _ hk)).le
    · simp [hts k hk]
  exact (mul_right_cancel₀ h3.ne' h1).symm

/-- The spectral gap of Lemma 4.3, for any top eigenvector which is positive on `V`. -/
theorem gap (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hv1 : ∑ j, v j ^ 2 = 1)
    (hpos : ∀ j ∈ st.V, 0 < v j) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j)
    (z : Fin n → ℝ) (hz : ∀ j, j ∉ st.V → z j = 0) (hzv : z ⬝ᵥ v = 0) :
    z ⬝ᵥ (M A st *ᵥ z) ≤ (L A st - eta n) * ∑ j, z j ^ 2 := by
  obtain ⟨v0, hv0, hv00, hmax⟩ := exists_max_nonneg (W A st + B A st) st.V hV
    (fun j _ k _ => N_nonneg A st j k)
  set lamN := v0 ⬝ᵥ ((W A st + B A st) *ᵥ v0) with hlam
  have hone : ∀ y : Fin n → ℝ, (∀ j, j ∉ st.V → y j = 0) → oneV st ⬝ᵥ y = ∑ j, y j := by
    intro y hy
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ st.V
    · simp [oneV, hj]
    · simp [oneV, hj, hy j hj]
  have hsum1 : 1 ≤ (∑ j, v0 j) ^ 2 := by
    rw [← hv0.2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hv00 j
  have hLge : lamN + eta n ≤ L A st := by
    have h1 := quad_le_L A st v0 hv0.1
    rw [hv0.2, mul_one, quad_M, hone v0 hv0.1, ← hlam] at h1
    have := mul_le_mul_of_nonneg_left hsum1 (eta_nonneg n)
    linarith
  set a := ∑ j, z j with ha
  set b := -∑ j, v j with hb
  have hbne : b ≠ 0 := by
    obtain ⟨j0, hj0⟩ := hV
    have : 0 < ∑ j, v j := by
      refine Finset.sum_pos' (fun k _ => ?_) ⟨j0, Finset.mem_univ _, hpos _ hj0⟩
      by_cases hk : k ∈ st.V
      · exact (hpos _ hk).le
      · simp [hs k hk]
    rw [hb]; exact neg_ne_zero.2 this.ne'
  set y := a • v + b • z with hy
  have hys : ∀ j, j ∉ st.V → y j = 0 := fun j hj => by simp [hy, hs j hj, hz j hj]
  have hysum : ∑ j, y j = 0 := by
    simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← ha]
    rw [hb]; ring
  have h1 := hmax y hys
  have hyM : y ⬝ᵥ ((W A st + B A st) *ᵥ y) = y ⬝ᵥ (M A st *ᵥ y) := by
    rw [quad_M, hone y hys, hysum]; ring
  have hvv : v ⬝ᵥ (M A st *ᵥ v) = L A st := by
    rw [dot_eig_supp A st v v _ hs hv]
    have : v ⬝ᵥ v = 1 := by rw [← hv1]; simp only [dotProduct, sq]
    rw [this, mul_one]
  have hzMv : z ⬝ᵥ (M A st *ᵥ v) = 0 := by
    rw [dot_eig_supp A st v z _ hz hv, hzv, mul_zero]
  have hvMz : v ⬝ᵥ (M A st *ᵥ z) = 0 := by rw [dot_M_comm, hzMv]
  have hquad : y ⬝ᵥ (M A st *ᵥ y) = a ^ 2 * L A st + b ^ 2 * (z ⬝ᵥ (M A st *ᵥ z)) := by
    simp only [hy, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hvv, hzMv, hvMz]
    ring
  have hnorm : ∑ j, y j ^ 2 = a ^ 2 + b ^ 2 * ∑ j, z j ^ 2 := by
    have : ∀ k, y k ^ 2 = a ^ 2 * v k ^ 2 + 2 * a * b * (z k * v k) + b ^ 2 * z k ^ 2 := by
      intro k; simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ k, z k * v k) = 0 from hzv, hv1]; ring
  rw [hyM, hquad, hnorm] at h1
  have hZ : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : b ^ 2 * (z ⬝ᵥ (M A st *ᵥ z)) ≤ b ^ 2 * (lamN * ∑ j, z j ^ 2) := by
    have : a ^ 2 * lamN ≤ a ^ 2 * L A st :=
      mul_le_mul_of_nonneg_left (by linarith [eta_nonneg n]) (sq_nonneg _)
    nlinarith
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) hZ)

/-! ### Facts at a clean state -/

end VecBalPoly.Dev.Static

/-! ### Targets -/

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Classical

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.Smooth

open Matrix VecBalPoly VecBalPoly.Dev.Static Filter Topology
open scoped ContDiff

variable {m n : ℕ}

/-! ### `max(t,0)^3` is `C²` -/

lemma hasDerivAt_max_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ (k + 2)) ((k + 2 : ℕ) * (max x 0) ^ (k + 1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have e : (fun t : ℝ => (max t 0) ^ (k + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [max_eq_right (le_of_lt ht), zero_pow (by lia)]
    rw [max_eq_right h.le, zero_pow (by lia : k + 1 ≠ 0), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  · subst h
    rw [max_self, zero_pow (by lia : k + 1 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, zero_pow (by lia : k + 2 ≠ 0), sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ (k + 2)) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · exact Asymptotics.isLittleO_pow_id (by lia)
  · have e : (fun t : ℝ => (max t 0) ^ (k + 2)) =ᶠ[𝓝 x] fun t => t ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [max_eq_left (le_of_lt ht)]
    rw [max_eq_left h.le]
    exact (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq e

lemma deriv_max_pow (k : ℕ) :
    deriv (fun t : ℝ => (max t 0) ^ (k + 2)) = fun x => ((k + 2 : ℕ) : ℝ) * (max x 0) ^ (k + 1) :=
  funext fun x => (hasDerivAt_max_pow k x).deriv

lemma contDiff_one_max_sq : ContDiff ℝ 1 (fun t : ℝ => (max t 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_max_pow 0 x).differentiableAt, ?_⟩
  rw [deriv_max_pow 0]
  fun_prop

/-- `t ↦ max(t,0)³` is `C²`. -/
theorem contDiff_max_cube : ContDiff ℝ 2 (fun t : ℝ => (max t 0) ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_max_pow 1 x).differentiableAt, by simp, ?_⟩
  rw [deriv_max_pow 1]
  exact contDiff_const.mul contDiff_one_max_sq

/-! ### Smoothness of the entries of `M` -/

lemma contDiff_apply_n (j : Fin n) : ContDiff ℝ ∞ (fun y : Fin n → ℝ => y j) :=
  contDiff_apply ℝ ℝ j

lemma contDiff_u (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => u A { st with x := y } i σ) := by
  have hd : ContDiff ℝ ∞ (fun y : Fin n → ℝ => st.c i + ∑ j ∈ st.T i, A i j * y j) :=
    contDiff_const.add (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply_n j))
  have hG : ContDiff ℝ ∞ (fun y : Fin n → ℝ => ∑ j ∈ st.T i, A i j ^ 2 * (1 - y j ^ 2)) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.sub ((contDiff_apply_n j).pow 2))
  have := ((((contDiff_const (c := sgn σ)).mul hd).sub (contDiff_const (c := 2 * K ^ 3))).div_const
    (st.r i)).add (hG.div_const (2 * st.r i ^ 2))
  exact this.add (contDiff_const (c := 12 * K))

/-- Every entry of `M` is a smooth function of the coloring. -/
theorem contDiff_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => M A { st with x := y } j k) := by
  have e : (fun y : Fin n → ℝ => M A { st with x := y } j k) = fun y =>
      (∑ i ∈ med A st, ∑ σ : Bool,
        K ^ 2 / (2 * st.r i ^ 4) * Real.exp (u A { st with x := y } i σ / (2 * K))
          * (p A st i j * p A st i k))
      + B A st j k + eta n * (oneV st j * oneV st k) := by
    funext y
    rw [M_apply, Matrix.add_apply, W_apply]
    rfl
  rw [e]
  refine ((ContDiff.sum fun i _ => ContDiff.sum fun σ _ => ?_).add contDiff_const).add
    contDiff_const
  exact (contDiff_const.mul (Real.contDiff_exp.comp
    ((contDiff_u A st i σ).div_const _))).mul contDiff_const

/-! ### The eigen-system and the inverse function theorem -/

/-- unknowns: coloring, vector, eigenvalue -/
abbrev E (n : ℕ) := (Fin n → ℝ) × ((Fin n → ℝ) × ℝ)

/-- the eigen-system `(y, v, l) ↦ (y, (M_V(y) v − l v ; v off V), ‖v‖²)` -/
noncomputable def sys (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : E n) : E n :=
  (z.1, fun j => if j ∈ st.V then
      (∑ k, M A { st with x := z.1 } j k * z.2.1 k) - z.2.2 * z.2.1 j else z.2.1 j,
    ∑ k, z.2.1 k ^ 2)

lemma contDiff_sys (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : ContDiff ℝ ∞ (sys A st) := by
  have hv : ∀ k : Fin n, ContDiff ℝ ∞ (fun z : E n => z.2.1 k) := fun k =>
    (contDiff_apply_n k).comp (contDiff_fst.comp contDiff_snd)
  refine contDiff_fst.prodMk (ContDiff.prodMk (contDiff_pi.2 fun j => ?_)
    (ContDiff.sum fun k _ => (hv k).pow 2))
  split_ifs
  · refine (ContDiff.sum fun k _ => ?_).sub ((contDiff_snd.comp contDiff_snd).mul (hv j))
    exact ((contDiff_M A st j k).comp contDiff_fst).mul (hv k)
  · exact hv j

lemma sys_fderiv_injective (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hv1 : ∑ j, v j ^ 2 = 1)
    (hpos : ∀ j ∈ st.V, 0 < v j) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j)
    (δ : E n) (hδ : fderiv ℝ (sys A st) (st.x, v, L A st) δ = 0) : δ = 0 := by
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  -- first component
  have h1 : δ.1 = 0 := by
    have h := hsys.fst
    have h' : HasFDerivAt (fun z : E n => (sys A st z).1)
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)) z0 := hasFDerivAt_fst
    have := congrArg (fun T : E n →L[ℝ] (Fin n → ℝ) => T δ) (h.unique h')
    simp only [ContinuousLinearMap.comp_apply, hδ, map_zero,
      ContinuousLinearMap.coe_fst'] at this
    exact this.symm
  obtain ⟨δy, dv, dl⟩ := δ
  simp only at h1
  subst h1
  -- derivative along the line
  have hline : HasDerivAt (fun t : ℝ => z0 + t • ((0 : Fin n → ℝ), dv, dl))
      ((0 : Fin n → ℝ), dv, dl) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((0 : Fin n → ℝ), dv, dl) : E n)).const_add z0
  have hcomp : HasDerivAt (fun t : ℝ => sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))) 0 0 := by
    have h0 : z0 + (0 : ℝ) • (((0 : Fin n → ℝ), dv, dl) : E n) = z0 := by simp
    have := (h0.symm ▸ hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0)
      (z0 + (0 : ℝ) • (((0 : Fin n → ℝ), dv, dl) : E n))).comp_hasDerivAt (0 : ℝ) hline
    rw [hδ] at this
    exact this
  have hcomp2 := hcomp.hasFDerivAt.snd
  have hA : HasDerivAt (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1) 0 0 := by
    have := hcomp2.fst.hasDerivAt
    simpa using this
  have hN : HasDerivAt (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.2) 0 0 := by
    have := hcomp2.snd.hasDerivAt
    simpa using this
  have hlin : ∀ (a b : ℝ), HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hx : ∀ t : ℝ, st.x + t • (0 : Fin n → ℝ) = st.x := fun t => by simp
  -- norm equation
  have hnorm : ∑ k, v k * dv k = 0 := by
    have h' : HasDerivAt (fun t : ℝ => ∑ k, (v k + t * dv k) ^ 2)
        (∑ k, 2 * (v k * dv k)) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have := (hlin (v k) (dv k)).fun_pow 2
      refine this.congr_deriv ?_
      simp; ring
    have := h'.unique hN
    rw [← Finset.mul_sum] at this
    linarith
  -- off `V`
  have hoff : ∀ j, j ∉ st.V → dv j = 0 := by
    intro j hj
    have h := hasDerivAt_pi.1 hA j
    have e : (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1 j)
        = fun t => v j + t * dv j := by
      funext t
      simp [sys, hj, hz0]
    rw [e] at h
    exact (hlin (v j) (dv j)).unique h
  have hon : ∀ j ∈ st.V, (M A st *ᵥ dv) j - L A st * dv j = dl * v j := by
    intro j hj
    have h := hasDerivAt_pi.1 hA j
    have e : (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1 j)
        = fun t => (∑ k, M A st j k * (v k + t * dv k))
            - (L A st + t * dl) * (v j + t * dv j) := by
      funext t
      simp only [sys, hz0, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, hx,
        if_pos hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e] at h
    have h' : HasDerivAt (fun t : ℝ => (∑ k, M A st j k * (v k + t * dv k))
          - (L A st + t * dl) * (v j + t * dv j))
        ((∑ k, M A st j k * dv k) - (dl * v j + L A st * dv j)) 0 := by
      refine (HasDerivAt.fun_sum fun k _ => (hlin (v k) (dv k)).const_mul _).sub ?_
      exact ((hlin (L A st) dl).mul (hlin (v j) (dv j))).congr_deriv (by ring)
    have := h'.unique h
    rw [Pi.zero_apply] at this
    have e2 : (M A st *ᵥ dv) j = ∑ k, M A st j k * dv k := rfl
    rw [e2]; linarith
  have hdvv : dv ⬝ᵥ v = 0 := by
    rw [dotProduct_comm]; exact hnorm
  have hdl : dl = 0 := by
    have h1 : v ⬝ᵥ (M A st *ᵥ dv) = 0 := by
      rw [dot_M_comm, dot_eig_supp A st v dv _ hoff hv, hdvv, mul_zero]
    have h2 : v ⬝ᵥ (M A st *ᵥ dv) = ∑ j, (L A st * (v j * dv j) + dl * v j ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ st.V
      · have := hon j hj
        rw [show (M A st *ᵥ dv) j = L A st * dv j + dl * v j by linarith]; ring
      · simp [hs j hj]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm, hv1] at h2
    linarith
  have heig : ∀ j ∈ st.V, (M A st *ᵥ dv) j = L A st * dv j := fun j hj => by
    have := hon j hj
    rw [hdl, zero_mul] at this
    linarith
  have hg := gap A st hV v hs hv1 hpos hv dv hoff hdvv
  rw [dot_eig_supp A st dv dv _ hoff heig] at hg
  have hsq : dv ⬝ᵥ dv = ∑ j, dv j ^ 2 := by simp only [dotProduct, sq]
  rw [hsq] at hg
  have heta := eta_pos_of st.V hV
  have hZ : 0 ≤ ∑ j, dv j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ0 : ∑ j, dv j ^ 2 = 0 := by
    have : eta n * ∑ j, dv j ^ 2 ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right this heta) hZ
  have hdv : dv = 0 := by
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (dv k))).1 hZ0 j
      (Finset.mem_univ j)
    simpa using this
  rw [hdv, hdl]; rfl

/-- `L` is smooth in the coloring at the state's own coloring (nonempty active set). -/
theorem contDiffAt_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ContDiffAt ℝ ∞ (fun y : Fin n → ℝ => L A { st with x := y }) st.x := by
  obtain ⟨v, hs, hv1, hpos, hv⟩ := exists_top A st hV
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (sys A st) z0).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
    exact sys_fderiv_injective A st hV v hs hv1 hpos hv δ hδ
  set e : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (sys A st) z0).toLinearMap hinj).toContinuousLinearEquiv
    with he
  have hf' : HasFDerivAt (sys A st) (e : E n →L[ℝ] E n) z0 := by
    have : (e : E n →L[ℝ] E n) = fderiv ℝ (sys A st) z0 := by
      exact ContinuousLinearMap.coe_injective rfl
    rw [this]; exact hsys
  have hf : ContDiffAt ℝ ∞ (sys A st) z0 := (contDiff_sys A st).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hf.localInverse hf' hn with hg
  have hgs : ContDiffAt ℝ ∞ g (sys A st z0) := hf.to_localInverse hf' hn
  have hg0 : g (sys A st z0) = z0 := hf.localInverse_apply_image hf' hn
  have hright : ∀ᶠ w in 𝓝 (sys A st z0), sys A st (g w) = w :=
    (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  have hval : sys A st z0 = (st.x, (0 : Fin n → ℝ), (1 : ℝ)) := by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) hv1)
    simp only [sys, hz0, Pi.zero_apply]
    split_ifs with hj
    · have e1 : (∑ k, M A st j k * v k) = (M A st *ᵥ v) j := rfl
      change (∑ k, M A st j k * v k) - L A st * v j = 0
      rw [e1, hv j hj, sub_self]
    · exact hs j hj
  set ι : (Fin n → ℝ) → E n := fun y => (y, (0 : Fin n → ℝ), (1 : ℝ)) with hι
  have hιs : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  have hι0 : ι st.x = sys A st z0 := hval.symm
  have hcomp : ContDiffAt ℝ ∞ (fun y => g (ι y)) st.x :=
    ContDiffAt.comp (g := g) (f := ι) st.x (hι0 ▸ hgs) hιs.contDiffAt
  have hlam : ContDiffAt ℝ ∞ (fun y => (g (ι y)).2.2) st.x := hcomp.snd.snd
  refine hlam.congr_of_eventuallyEq ?_
  have hT : Tendsto ι (𝓝 st.x) (𝓝 (sys A st z0)) := by
    rw [← hι0]; exact hιs.continuous.tendsto _
  have h1 : ∀ᶠ y in 𝓝 st.x, sys A st (g (ι y)) = ι y := hT.eventually hright
  have h2 : ∀ᶠ y in 𝓝 st.x, ∀ j ∈ st.V, 0 < (g (ι y)).2.1 j := by
    have hc : ContinuousAt (fun y => g (ι y)) st.x := hcomp.continuousAt
    have hx0 : g (ι st.x) = z0 := by rw [hι0, hg0]
    rw [eventually_all_finset]
    intro j hj
    have hcj : ContinuousAt (fun y => (g (ι y)).2.1 j) st.x :=
      (continuous_apply j).continuousAt.comp hc.snd.fst
    refine hcj.eventually_const_lt ?_
    show 0 < (g (ι st.x)).2.1 j
    rw [hx0]; exact hpos j hj
  filter_upwards [h1, h2] with y hy1 hy2
  set zz := g (ι y) with hzz
  have hy : zz.1 = y := congrArg Prod.fst hy1
  have heq : ∀ j, (sys A st zz).2.1 j = 0 := fun j => by rw [hy1]; rfl
  have hsupp : ∀ j, j ∉ st.V → zz.2.1 j = 0 := fun j hj => by
    have := heq j
    simpa [sys, hj] using this
  have heig : ∀ j ∈ st.V, (M A { st with x := y } *ᵥ zz.2.1) j = zz.2.2 * zz.2.1 j := by
    intro j hj
    have := heq j
    simp only [sys, if_pos hj, hy] at this
    exact sub_eq_zero.1 this
  exact (eq_L_of_pos_eigen A { st with x := y } hV zz.2.1 zz.2.2 hsupp hy2 heig).symm

/-- `L` is a smooth function of the coloring, for every state (`V, Tᵢ, cᵢ, rᵢ` fixed). -/
theorem contDiff_L_all (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => L A { st with x := y }) := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · have : (fun y : Fin n → ℝ => L A { st with x := y }) = fun _ => 0 := by
      funext y; simp [L, h]
    rw [this]; exact contDiff_const
  · rw [contDiff_iff_contDiffAt]
    intro y
    exact contDiffAt_L A { st with x := y } h

/-- `Φ(y) = max(L(y) − 1, 0)³ − η‖y‖²` is `C²` (every state). -/
theorem contDiff_phiAt (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    ContDiff ℝ 2 (phiAt A st) := by
  have hL : ContDiff ℝ 2 (fun y : Fin n → ℝ => L A { st with x := y }) :=
    (contDiff_L_all A st).of_le (WithTop.coe_le_coe.2 le_top)
  have h1 := contDiff_max_cube.comp (hL.sub (contDiff_const (c := (1 : ℝ))))
  have h2 : ContDiff ℝ 2 (fun y : Fin n → ℝ => eta n * ∑ j, y j ^ 2) :=
    contDiff_const.mul (ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2)
  exact h1.sub h2

end VecBalPoly.Dev.Smooth
end

section
set_option autoImplicit false
set_option linter.all false

/-! The mathematics of Appendix D.3: an orthogonal basis without square roots, the projector, the
matrix `Q`, and the guarantees of the direction. -/

namespace VecBalPoly.Dev.L21

open Matrix Finset VecBalPoly

/-! ### Gram–Schmidt without square roots, on `ℕ`-indexed vectors -/

noncomputable def dot (n : ℕ) (a b : ℕ → ℝ) : ℝ := ∑ j ∈ range n, a j * b j

noncomputable def gstep (n : ℕ) (w b : ℕ → ℝ) : ℕ → ℝ :=
  fun j => w j - dot n w b / dot n b b * b j

/-- `w` after removing the components along the rows `B 0, …, B (l-1)`, one at a time. -/
noncomputable def gsIn (n : ℕ) (B : ℕ → ℕ → ℝ) (w : ℕ → ℝ) : ℕ → (ℕ → ℝ)
  | 0 => w
  | l + 1 => gstep n (gsIn n B w l) (B l)

/-- The rows after the first `K` of them have been processed in place. -/
noncomputable def gsOut (n : ℕ) (e : ℕ → ℕ → ℝ) : ℕ → (ℕ → ℕ → ℝ)
  | 0 => e
  | K + 1 => Function.update (gsOut n e K) K (gsIn n (gsOut n e K) (gsOut n e K K) K)

noncomputable def basis (n : ℕ) (e : ℕ → ℕ → ℝ) (k : ℕ) : ℕ → ℝ := gsOut n e (k + 1) k

lemma gsOut_ge (n : ℕ) (e : ℕ → ℕ → ℝ) (K k : ℕ) (h : K ≤ k) : gsOut n e K k = e k := by
  induction K with
  | zero => rfl
  | succ K ih =>
      simp only [gsOut]
      rw [Function.update_of_ne (by omega), ih (by omega)]

lemma gsOut_lt (n : ℕ) (e : ℕ → ℕ → ℝ) (K k : ℕ) (h : k < K) : gsOut n e K k = basis n e k := by
  induction K with
  | zero => omega
  | succ K ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | h1
      · simp only [gsOut]
        rw [Function.update_of_ne (by omega), ih h1]
      · subst h1; rfl

lemma gsIn_congr (n : ℕ) (B B' : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (l : ℕ) (h : ∀ i < l, B i = B' i) :
    gsIn n B w l = gsIn n B' w l := by
  induction l with
  | zero => rfl
  | succ l ih =>
      simp only [gsIn]
      rw [ih (fun i hi => h i (by omega)), h l (by omega)]

lemma basis_eq (n : ℕ) (e : ℕ → ℕ → ℝ) (k : ℕ) : basis n e k = gsIn n (basis n e) (e k) k := by
  conv_lhs => unfold basis
  simp only [gsOut, Function.update_self]
  rw [gsOut_ge n e k k le_rfl]
  exact gsIn_congr n _ _ _ _ (fun i hi => gsOut_lt n e k i hi)

lemma dot_comm (n : ℕ) (a b : ℕ → ℝ) : dot n a b = dot n b a :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma dot_gstep (n : ℕ) (w b v : ℕ → ℝ) :
    dot n (gstep n w b) v = dot n w v - dot n w b / dot n b b * dot n b v := by
  have key : ∀ c : ℝ, ∑ j ∈ range n, (w j - c * b j) * v j
      = (∑ j ∈ range n, w j * v j) - c * ∑ j ∈ range n, b j * v j := by
    intro c
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  exact key _

lemma zero_of_dot_self (n : ℕ) (b : ℕ → ℝ) (h : dot n b b = 0) (v : ℕ → ℝ) : dot n b v = 0 := by
  have := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (b j))).1 h
  refine sum_eq_zero fun j hj => ?_
  rw [mul_self_eq_zero.1 (this j hj), zero_mul]

lemma div_cancel' (n : ℕ) (b : ℕ → ℝ) (v : ℕ → ℝ) :
    dot n b v / dot n b b * dot n b b = dot n b v := by
  by_cases h : dot n b b = 0
  · rw [h, mul_zero, zero_of_dot_self n b h]
  · exact div_mul_cancel₀ _ h

variable (n : ℕ) (e : ℕ → ℕ → ℝ)

lemma orth_aux (B : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (k : ℕ)
    (hB : ∀ i < k, ∀ j < k, i ≠ j → dot n (B i) (B j) = 0) :
    ∀ L ≤ k, ∀ j < L, dot n (gsIn n B w L) (B j) = 0 := by
  intro L
  induction L with
  | zero => intro _ j hj; omega
  | succ L ih =>
      intro hL j hj
      simp only [gsIn]
      rw [dot_gstep]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · rw [ih (by omega) j h, hB L (by omega) j (by omega) (by omega)]; ring
      · subst h
        rw [dot_comm n (gsIn n B w j) (B j), div_cancel', sub_self]

lemma orth (k i : ℕ) (hi : i < k) : dot n (basis n e k) (basis n e i) = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [basis_eq n e k]
    refine orth_aux n (basis n e) (e k) k (fun a ha b hb hab => ?_) k le_rfl i hi
    rcases lt_or_gt_of_ne hab with h | h
    · rw [dot_comm]; exact ih b hb a h
    · exact ih a ha b h

lemma orth' (i j : ℕ) (h : i ≠ j) : dot n (basis n e i) (basis n e j) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [dot_comm]; exact orth n e j i h
  · exact orth n e i j h

lemma span_basis (u : ℕ → ℝ) (N : ℕ) (h : ∀ k < N, dot n (e k) u = 0) :
    ∀ k < N, dot n (basis n e k) u = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [basis_eq n e k]
    have : ∀ L ≤ k, dot n (gsIn n (basis n e) (e k) L) u = 0 := by
      intro L
      induction L with
      | zero => intro _; exact h k hk
      | succ L ih2 =>
          intro hL
          simp only [gsIn]
          rw [dot_gstep, ih2 (by omega), ih L (by omega) (by omega)]; ring
    exact this k le_rfl

lemma span_e (v : ℕ → ℝ) (N : ℕ) (h : ∀ k < N, dot n (basis n e k) v = 0) :
    ∀ k < N, dot n (e k) v = 0 := by
  intro k hk
  have : ∀ L ≤ k, dot n (gsIn n (basis n e) (e k) L) v = dot n (e k) v := by
    intro L
    induction L with
    | zero => intro _; rfl
    | succ L ih =>
        intro hL
        simp only [gsIn]
        rw [dot_gstep, ih (by omega), h L (by omega)]; ring
  rw [← this k le_rfl, ← basis_eq]
  exact h k hk

noncomputable def Pm (N : ℕ) (j l : ℕ) : ℝ :=
  (if j = l then 1 else 0)
    - ∑ k ∈ range N, basis n e k j * basis n e k l / dot n (basis n e k) (basis n e k)

noncomputable def Pv (N : ℕ) (v : ℕ → ℝ) : ℕ → ℝ := fun j => ∑ l ∈ range n, Pm n e N j l * v l

lemma Pm_symm (N j l : ℕ) : Pm n e N j l = Pm n e N l j := by
  unfold Pm
  congr 1
  · simp only [eq_comm]
  · exact sum_congr rfl fun k _ => by rw [mul_comm]

lemma Pv_eq (N : ℕ) (v : ℕ → ℝ) (j : ℕ) (hj : j < n) :
    Pv n e N v j = v j - ∑ k ∈ range N,
      basis n e k j * (dot n (basis n e k) v / dot n (basis n e k) (basis n e k)) := by
  unfold Pv Pm
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_range.2 hj)]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [show dot n (basis n e k) v = ∑ l ∈ range n, basis n e k l * v l from rfl]
  rw [sum_div, mul_sum]
  exact sum_congr rfl fun l _ => by ring

lemma basis_Pv (N : ℕ) (v : ℕ → ℝ) (i : ℕ) (hi : i < N) :
    dot n (basis n e i) (Pv n e N v) = 0 := by
  have h1 : dot n (basis n e i) (Pv n e N v) = dot n (basis n e i) v - ∑ k ∈ range N,
      dot n (basis n e i) (basis n e k)
        * (dot n (basis n e k) v / dot n (basis n e k) (basis n e k)) := by
    unfold dot
    have : ∀ j ∈ range n, basis n e i j * Pv n e N v j = basis n e i j * v j - ∑ k ∈ range N,
        basis n e i j * basis n e k j * (dot n (basis n e k) v
          / dot n (basis n e k) (basis n e k)) := by
      intro j hj
      rw [Pv_eq n e N v j (mem_range.1 hj), mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    rfl
  rw [h1, sum_eq_single i]
  · rw [mul_comm, div_cancel', sub_self]
  · intro k _ hk
    rw [orth' n e i k hk.symm, zero_mul]
  · intro h
    exact absurd (mem_range.2 hi) h

lemma e_Pv (N : ℕ) (v : ℕ → ℝ) (k : ℕ) (hk : k < N) : dot n (e k) (Pv n e N v) = 0 :=
  span_e n e _ N (fun i hi => basis_Pv n e N v i hi) k hk

lemma Pv_fix (N : ℕ) (u : ℕ → ℝ) (h : ∀ k < N, dot n (e k) u = 0) (j : ℕ) (hj : j < n) :
    Pv n e N u j = u j := by
  rw [Pv_eq n e N u j hj, sum_eq_zero, sub_zero]
  intro k hk
  rw [span_basis n e u N h k (mem_range.1 hk), zero_div, mul_zero]

/-- `zᵀ(I − P)z ≥ 0`. -/
lemma quad_Pv_le (N : ℕ) (z : ℕ → ℝ) : dot n z (Pv n e N z) ≤ dot n z z := by
  have h1 : dot n z (Pv n e N z) = dot n z z - ∑ k ∈ range N,
      dot n (basis n e k) z ^ 2 / dot n (basis n e k) (basis n e k) := by
    unfold dot
    have : ∀ j ∈ range n, z j * Pv n e N z j = z j * z j - ∑ k ∈ range N,
        basis n e k j * z j * (dot n (basis n e k) z / dot n (basis n e k) (basis n e k)) := by
      intro j hj
      rw [Pv_eq n e N z j (mem_range.1 hj), mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, pow_two, mul_div_assoc]
    rfl
  rw [h1]
  have : 0 ≤ ∑ k ∈ range N,
      dot n (basis n e k) z ^ 2 / dot n (basis n e k) (basis n e k) :=
    sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => mul_self_nonneg _)
  linarith

/-! ### The rows of `E` -/

variable {m : ℕ} {n}

noncomputable def ext (f : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then f ⟨j, h⟩ else 0

@[simp] lemma ext_fin (f : Fin n → ℝ) (j : Fin n) : ext f j = f j := by
  simp [ext, j.isLt]

lemma dot_ext (a b : Fin n → ℝ) : dot n (ext a) (ext b) = a ⬝ᵥ b := by
  unfold dot dotProduct
  rw [← Fin.sum_univ_eq_sum_range (fun j => ext a j * ext b j) n]
  simp

open Classical in
noncomputable def rowL (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) : Fin n → ℝ :=
  fun j => if IsLarge A st i then VecBalPoly.b A st i j else 0

open Classical in
noncomputable def rowU (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    Fin n → ℝ :=
  fun j => if IsMedium A st i ∧ -1 ≤ u A st i σ then gradU A st i σ j else 0

noncomputable def rowg (st : St m n) (g : Fin n → ℝ) : Fin n → ℝ :=
  fun j => if j ∈ st.V then g j else 0

noncomputable def rowE (st : St m n) (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then (if i ∈ st.V then 0 else 1) else 0

noncomputable def erow (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (g : Fin n → ℝ) (k : ℕ) :
    ℕ → ℝ :=
  if h : k < m then ext (rowL A st ⟨k, h⟩)
  else if h2 : k - m < m then ext (rowU A st ⟨k - m, h2⟩ true)
  else if h3 : k - (m + m) < m then ext (rowU A st ⟨k - (m + m), h3⟩ false)
  else if k = 3 * m then ext (rowg st g)
  else if h4 : k - (3 * m + 1) < n then ext (rowE st ⟨k - (3 * m + 1), h4⟩)
  else 0

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (g : Fin n → ℝ)

lemma erow_L (i : Fin m) : erow A st g i.val = ext (rowL A st i) := by
  unfold erow; rw [dif_pos i.isLt]

lemma erow_t (i : Fin m) : erow A st g (m + i.val) = ext (rowU A st i true) := by
  have := i.isLt
  unfold erow
  rw [dif_neg (by omega), dif_pos (show m + i.val - m < m by omega)]
  congr 3
  omega

lemma erow_f (i : Fin m) : erow A st g (m + m + i.val) = ext (rowU A st i false) := by
  have := i.isLt
  unfold erow
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (show m + m + i.val - (m + m) < m by omega)]
  congr 3
  omega

lemma erow_g : erow A st g (3 * m) = ext (rowg st g) := by
  unfold erow
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_pos rfl]

lemma erow_E (i : Fin n) : erow A st g (3 * m + 1 + i.val) = ext (rowE st i) := by
  have := i.isLt
  unfold erow
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega),
    dif_pos (show 3 * m + 1 + i.val - (3 * m + 1) < n by omega)]
  congr 2
  apply Fin.ext
  show 3 * m + 1 + i.val - (3 * m + 1) = i.val
  omega

/-! ### The matrices -/

noncomputable def Pmat : Matrix (Fin n) (Fin n) ℝ :=
  fun j l => Pm n (erow A st g) (3 * m + 1 + n) j l

noncomputable def vind (st : St m n) (j : Fin n) : ℝ := if j ∈ st.V then 1 else 0

variable (H : Matrix (Fin n) (Fin n) ℝ)

noncomputable def Hp : Matrix (Fin n) (Fin n) ℝ :=
  fun j l => H j l * vind st j * vind st l + (if j = l then eta n else 0)

noncomputable def Qm : Matrix (Fin n) (Fin n) ℝ :=
  Pmat A st g * (Hp st H * Pmat A st g) + 1 - Pmat A st g

lemma Pmat_symm : (Pmat A st g).transpose = Pmat A st g := by
  ext j l; exact Pm_symm _ _ _ _ _

lemma Pmat_ext (z : Fin n → ℝ) (j : Fin n) :
    (Pmat A st g *ᵥ z) j = Pv n (erow A st g) (3 * m + 1 + n) (ext z) j := by
  unfold Pv
  rw [← Fin.sum_univ_eq_sum_range
    (fun l => Pm n (erow A st g) (3 * m + 1 + n) j l * ext z l) n]
  simp only [ext_fin]
  rfl

lemma ext_Pmat (z : Fin n → ℝ) (j : ℕ) (hj : j < n) :
    ext (Pmat A st g *ᵥ z) j = Pv n (erow A st g) (3 * m + 1 + n) (ext z) j := by
  have := Pmat_ext A st g z ⟨j, hj⟩
  simpa [ext, hj] using this

lemma row_Pmat (z : Fin n → ℝ) (k : ℕ) (hk : k < 3 * m + 1 + n) (r : Fin n → ℝ)
    (hr : erow A st g k = ext r) : r ⬝ᵥ (Pmat A st g *ᵥ z) = 0 := by
  rw [← dot_ext, ← hr]
  have := e_Pv n (erow A st g) (3 * m + 1 + n) (ext z) k hk
  rw [← this]
  exact sum_congr rfl fun j hj => by rw [ext_Pmat A st g z j (mem_range.1 hj)]

lemma Pmat_fix (z : Fin n → ℝ) (h : ∀ k < 3 * m + 1 + n, dot n (erow A st g k) (ext z) = 0) :
    Pmat A st g *ᵥ z = z := by
  funext j
  rw [Pmat_ext, Pv_fix n _ _ _ h j j.isLt, ext_fin]

lemma Pmat_quad_le (z : Fin n → ℝ) : z ⬝ᵥ (Pmat A st g *ᵥ z) ≤ z ⬝ᵥ z := by
  have := quad_Pv_le n (erow A st g) (3 * m + 1 + n) (ext z)
  rw [← dot_ext z z, ← dot_ext]
  refine le_trans (le_of_eq ?_) this
  exact sum_congr rfl fun j hj => by rw [ext_Pmat A st g z j (mem_range.1 hj)]

lemma Qm_quad (z : Fin n → ℝ) :
    z ⬝ᵥ (Qm A st g H *ᵥ z) = (Pmat A st g *ᵥ z) ⬝ᵥ (Hp st H *ᵥ (Pmat A st g *ᵥ z))
      + (z ⬝ᵥ z - z ⬝ᵥ (Pmat A st g *ᵥ z)) := by
  unfold Qm
  rw [sub_mulVec, add_mulVec, one_mulVec, dotProduct_sub, dotProduct_add, ← mulVec_mulVec,
    ← mulVec_mulVec]
  have : z ⬝ᵥ (Pmat A st g *ᵥ (Hp st H *ᵥ (Pmat A st g *ᵥ z)))
      = (Pmat A st g *ᵥ z) ⬝ᵥ (Hp st H *ᵥ (Pmat A st g *ᵥ z)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, Pmat_symm]
  rw [this]; ring

lemma Qm_symm (hsym : ∀ j ∈ st.V, ∀ k ∈ st.V, H j k = H k j) : (Qm A st g H).IsSymm := by
  have hH : (Hp st H).transpose = Hp st H := by
    ext j l
    simp only [transpose_apply, Hp]
    congr 1
    · unfold vind
      by_cases hj : j ∈ st.V
      · by_cases hl : l ∈ st.V
        · rw [hsym l hl j hj]; ring
        · simp [hl]
      · simp [hj]
    · simp only [eq_comm]
  unfold Matrix.IsSymm Qm
  rw [transpose_sub, transpose_add, transpose_mul, transpose_mul, hH, Pmat_symm,
    transpose_one, Matrix.mul_assoc]

lemma neg_eig (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) (v : Fin n → ℝ)
    (hv : v ⬝ᵥ (Q *ᵥ v) < 0) :
    ∃ μ : ℝ, μ < 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' Q) μ := by
  have hh : Q.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hQ
  have : ∃ i, hh.eigenvalues i < 0 := by
    by_contra hc
    push Not at hc
    have hp := (hh.posSemidef_iff_eigenvalues_nonneg).2 (fun i => hc i)
    have := hp.dotProduct_mulVec_nonneg v
    rw [star_trivial] at this
    linarith
  obtain ⟨i, hi⟩ := this
  refine ⟨_, hi, ?_⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := (hh.eigenvectorBasis i : Fin n → ℝ)) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hh.mulVec_eigenvectorBasis i
  · intro h0
    have h1 := hh.eigenvectorBasis.orthonormal.ne_zero i
    apply h1
    ext j
    exact congrFun h0 j

/-! ### Derivatives of `Φ` on vectors supported on `V` -/

lemma sum_single (h : Fin n → ℝ) : h = ∑ j, h j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
  conv_lhs => rw [← Finset.univ_sum_single h]
  refine sum_congr rfl fun j _ => ?_
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

lemma clm_sum (f : (Fin n → ℝ) →L[ℝ] ℝ) (h : Fin n → ℝ) :
    f h = ∑ j, h j * f (Pi.single j 1) := by
  conv_lhs => rw [sum_single h]
  rw [map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

lemma sum_supp (V : Finset (Fin n)) (h f : Fin n → ℝ) (hh : ∀ j, j ∉ V → h j = 0) :
    ∑ j, h j * f j = ∑ j ∈ V, h j * f j :=
  (sum_subset (subset_univ V) (fun j _ hj => by rw [hh j hj, zero_mul])).symm

lemma dPhi_eq (h : Fin n → ℝ) (hh : ∀ j, j ∉ st.V → h j = 0) :
    dPhi A st h = ∑ j ∈ st.V, gradPhi A st j * h j := by
  unfold dPhi
  rw [clm_sum, sum_supp st.V h _ hh]
  refine sum_congr rfl fun j hj => ?_
  unfold gradPhi dPhi
  rw [if_pos hj, mul_comm]

lemma d2Phi_eq (h : Fin n → ℝ) (hh : ∀ j, j ∉ st.V → h j = 0) :
    d2Phi A st h = ∑ j ∈ st.V, h j * (hessPhi A st *ᵥ h) j := by
  have c2 := VecBalPoly.Dev.Smooth.contDiff_phiAt A st
  have hd : ∀ k : Fin n, DifferentiableAt ℝ
      (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x := fun k => by
    have : ContDiff ℝ 1 (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) :=
      (c2.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact this.differentiable (by norm_num) _
  have e : (fun y => fderiv ℝ (phiAt A st) y h)
      = fun y => ∑ k, h k * fderiv ℝ (phiAt A st) y (Pi.single k 1) := by
    funext y; exact clm_sum _ _
  have e2 : fderiv ℝ (fun y => ∑ k, h k * fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x h
      = ∑ k, h k * fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x h := by
    rw [fderiv_fun_sum (fun k _ => (hd k).const_mul (h k)),
      ContinuousLinearMap.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [fderiv_const_mul (hd k)]
    rfl
  unfold d2Phi
  rw [e, e2]
  have e3 : ∀ k, fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x h
      = ∑ j, h j * fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x
          (Pi.single j 1) := fun k => clm_sum _ _
  simp only [e3, mul_sum]
  rw [sum_comm, ← sum_subset (subset_univ st.V) (fun j _ hj => by
    refine sum_eq_zero fun k _ => ?_
    rw [hh j hj]; ring)]
  refine sum_congr rfl fun j hj => ?_
  unfold mulVec dotProduct
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  show h k * (h j * fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x
      (Pi.single j 1)) = h j * (hessPhi A st j k * h k)
  by_cases hk : k ∈ st.V
  · have : hessPhi A st j k
        = fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x (Pi.single j 1) :=
      if_pos ⟨hj, hk⟩
    rw [this]; ring
  · rw [hh k hk]; ring

lemma cs (V : Finset (Fin n)) (a h : Fin n → ℝ) (ε ρ : ℝ) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (ha : Real.sqrt (∑ j ∈ V, a j ^ 2) ≤ ε) (hh : ∑ j, h j ^ 2 ≤ ρ ^ 2) :
    |∑ j ∈ V, a j * h j| ≤ ε * ρ := by
  have h1 := sum_mul_sq_le_sq_mul_sq V a h
  have h2 : ∑ j ∈ V, a j ^ 2 ≤ ε ^ 2 := (Real.sqrt_le_left hε).1 ha
  have h3 : ∑ j ∈ V, h j ^ 2 ≤ ρ ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun _ _ _ => sq_nonneg _)).trans hh
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hε hρ)
  rw [mul_pow]
  exact h1.trans (mul_le_mul h2 h3 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

/-! ### The constants -/

lemma eps_facts (hn : 17 ≤ n) : 0 < epsA n ∧ epsA n < 1 ∧ epsA n ≤ eta n / 4 ∧ 0 < eta n ∧
    epsA n = 1 / (17592186044416 * (n : ℝ) ^ 4) := by
  have hn' : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e1 : eta n = 1 / (16 * (n : ℝ)) := by unfold eta K; rfl
  have e2 : epsA n = 1 / (17592186044416 * (n : ℝ) ^ 4) := by
    unfold epsA tau eta K Hc
    field_simp
    ring
  have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have h5 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨by rw [e2]; positivity, ?_, ?_, by rw [e1]; positivity, e2⟩
  · rw [e2, div_lt_one (by positivity)]
    linarith
  · rw [e2, e1, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    linarith

/-! ### The guarantees -/

/-- The approximation guarantees of Lemma D.1 (with `ε = epsA n`). -/
structure Approx : Prop where
  sym : ∀ j ∈ st.V, ∀ k ∈ st.V, H j k = H k j
  grad : Real.sqrt (∑ j ∈ st.V, (g j - gradPhi A st j) ^ 2) ≤ epsA n
  hess : ∀ h : Fin n → ℝ, (∀ j, j ∉ st.V → h j = 0) →
    Real.sqrt (∑ j ∈ st.V, ((H - hessPhi A st) *ᵥ h) j ^ 2)
      ≤ epsA n * Real.sqrt (∑ j, h j ^ 2)

lemma Hp_quad (h : Fin n → ℝ) (hh : ∀ j, j ∉ st.V → h j = 0) :
    h ⬝ᵥ (Hp st H *ᵥ h) = (∑ j ∈ st.V, h j * (H *ᵥ h) j) + eta n * ∑ j, h j ^ 2 := by
  have v : ∀ j, vind st j * h j = h j := fun j => by
    unfold vind
    by_cases hj : j ∈ st.V
    · rw [if_pos hj, one_mul]
    · rw [hh j hj, mul_zero]
  have e : ∀ j, (Hp st H *ᵥ h) j = vind st j * (H *ᵥ h) j + eta n * h j := fun j => by
    unfold mulVec dotProduct Hp
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_univ _), mul_sum]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    conv_rhs => rw [← v l]
    ring
  rw [← sum_supp st.V h _ hh]
  unfold dotProduct
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [e]
  linear_combination ((H *ᵥ h) j) * v j

lemma hess_close (hn : 17 ≤ n) (ha : Approx A st g H) (h : Fin n → ℝ)
    (hh : ∀ j, j ∉ st.V → h j = 0) :
    |d2Phi A st h - ∑ j ∈ st.V, h j * (H *ᵥ h) j| ≤ epsA n * ∑ j, h j ^ 2 := by
  have hε := (eps_facts hn).1.le
  set S := ∑ j, h j ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := cs st.V (fun j => ((H - hessPhi A st) *ᵥ h) j) h (epsA n * Real.sqrt S)
    (Real.sqrt S) (mul_nonneg hε (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) (ha.hess h hh)
    (by rw [Real.sq_sqrt hS0])
  rw [mul_assoc, Real.mul_self_sqrt hS0] at h1
  rw [d2Phi_eq A st h hh, abs_sub_comm, ← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg _ (sum_congr rfl fun j _ => ?_))) h1
  rw [sub_mulVec, Pi.sub_apply]; ring

theorem good_dir (hn : 17 ≤ n) (hcl : IsClean A st) (hcard : K < (st.V.card : ℝ))
    (hL : L A st ≤ 2) (ha : Approx A st g H) :
    (Qm A st g H).IsSymm ∧
    (∃ μ : ℝ, μ < 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' (Qm A st g H)) μ) ∧
    ∀ z : Fin n → ℝ, z ⬝ᵥ (Qm A st g H *ᵥ z) < 0 →
      (Pmat A st g *ᵥ z) ≠ 0 ∧
      ∀ (h : Fin n → ℝ) (c : ℝ), 0 < c → (∀ j, h j = c * (Pmat A st g *ᵥ z) j) →
        1 / 4 ≤ ∑ j, h j ^ 2 → ∑ j, h j ^ 2 ≤ 1 → GoodDir A st h := by
  obtain ⟨hε, hε1, hε4, hη, _⟩ := eps_facts hn
  have hsym := Qm_symm A st g H ha.sym
  refine ⟨hsym, ?_, fun z hz => ?_⟩
  · -- the existence of negative curvature
    obtain ⟨v, vsupp, vunit, vg, vlarge, vbar, vd2⟩ :=
      VecBalPoly.proposition_4_5 m n A st hcl hcard hL (rowg st g)
    have vE : ∀ k < 3 * m + 1 + n, dot n (erow A st g k) (ext v) = 0 := by
      intro k hk
      unfold erow
      split_ifs with h1 h2 h3 h4 h5
      · rw [dot_ext]
        unfold rowL
        by_cases hl : IsLarge A st ⟨k, h1⟩
        · simp only [if_pos hl]
          exact vlarge _ hl
        · simp only [if_neg hl]
          exact zero_dotProduct v
      · rw [dot_ext]
        unfold rowU
        by_cases hl : IsMedium A st ⟨k - m, h2⟩ ∧ -1 ≤ u A st ⟨k - m, h2⟩ true
        · simp only [if_pos hl]
          exact vbar _ _ hl.1 hl.2
        · simp only [if_neg hl]
          exact zero_dotProduct v
      · rw [dot_ext]
        unfold rowU
        by_cases hl : IsMedium A st ⟨k - (m + m), h3⟩ ∧ -1 ≤ u A st ⟨k - (m + m), h3⟩ false
        · simp only [if_pos hl]
          exact vbar _ _ hl.1 hl.2
        · simp only [if_neg hl]
          exact zero_dotProduct v
      · rw [dot_ext]; exact vg
      · rw [dot_ext]
        refine sum_eq_zero fun j _ => ?_
        unfold rowE
        by_cases hj : j = ⟨k - (3 * m + 1), h5⟩
        · rw [if_pos hj]
          by_cases hv : (⟨k - (3 * m + 1), h5⟩ : Fin n) ∈ st.V
          · rw [if_pos hv, zero_mul]
          · rw [hj, vsupp _ hv, mul_zero]
        · rw [if_neg hj, zero_mul]
      · simp [dot]
    refine neg_eig _ hsym v ?_
    rw [Qm_quad, Pmat_fix A st g v vE, sub_self, add_zero, Hp_quad st H v vsupp, vunit, mul_one]
    have := abs_le.1 (hess_close A st g H hn ha v vsupp)
    rw [vunit, mul_one] at this
    linarith [this.1]
  · set h0 := Pmat A st g *ᵥ z with hh0
    have hrow : ∀ k < 3 * m + 1 + n, ∀ r : Fin n → ℝ, erow A st g k = ext r → r ⬝ᵥ h0 = 0 :=
      fun k hk r hr => row_Pmat A st g z k hk r hr
    have supp : ∀ j, j ∉ st.V → h0 j = 0 := by
      intro j hj
      have := hrow (3 * m + 1 + j.val) (by omega) _ (erow_E A st g j)
      unfold dotProduct rowE at this
      simp only [ite_mul, zero_mul] at this
      rw [sum_ite_eq' univ j, if_pos (mem_univ _), if_neg hj, one_mul] at this
      exact this
    have neg : h0 ⬝ᵥ (Hp st H *ᵥ h0) < 0 := by
      have h1 := Qm_quad A st g H z
      have h2 := Pmat_quad_le A st g z
      rw [← hh0] at h1 h2
      linarith
    have ne0 : h0 ≠ 0 := by
      intro e
      rw [e] at neg
      simp at neg
    refine ⟨ne0, fun h c hc hh hlo hhi => ?_⟩
    have hhe : h = c • h0 := funext fun j => by rw [hh j]; rfl
    have hsupp : ∀ j, j ∉ st.V → h j = 0 := fun j hj => by rw [hh j, supp j hj, mul_zero]
    have orthr : ∀ k < 3 * m + 1 + n, ∀ r : Fin n → ℝ, erow A st g k = ext r → r ⬝ᵥ h = 0 :=
      fun k hk r hr => by rw [hhe, dotProduct_smul, hrow k hk r hr, smul_zero]
    have negh : h ⬝ᵥ (Hp st H *ᵥ h) < 0 := by
      rw [hhe, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc neg)
    set S := ∑ j, h j ^ 2 with hS
    have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨hsupp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hl
      have key : rowL A st i ⬝ᵥ h = 0 := orthr i.val (by omega) _ (erow_L A st g i)
      rw [← key]
      unfold dotProduct rowL
      simp only [if_pos hl]
      rw [← sum_subset (subset_univ (st.T i)) (fun j _ hj => by simp [VecBalPoly.b, hj])]
      exact sum_congr rfl fun j hj => by simp [VecBalPoly.b, hj]
    · intro i σ hmd hu
      have key : rowU A st i σ ⬝ᵥ h = 0 := by
        have := i.isLt
        cases σ
        · exact orthr (m + m + i.val) (by omega) _ (erow_f A st g i)
        · exact orthr (m + i.val) (by omega) _ (erow_t A st g i)
      have e : rowU A st i σ = gradU A st i σ := funext fun j => by
        unfold rowU; rw [if_pos ⟨hmd, hu⟩]
      rwa [e] at key
    · refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq (by norm_num)) hlo)
    · rw [Real.sqrt_le_left zero_le_one, one_pow]; exact hhi
    · have h1 := orthr (3 * m) (by omega) _ (erow_g A st g)
      have h2 : ∑ j ∈ st.V, g j * h j = 0 := by
        rw [← h1]
        unfold dotProduct rowg
        rw [← sum_subset (subset_univ st.V) (fun j _ hj => by rw [if_neg hj, zero_mul])]
        exact sum_congr rfl fun j hj => by rw [if_pos hj]
      have h3 := cs st.V (fun j => g j - gradPhi A st j) h (epsA n) 1 hε.le zero_le_one ha.grad
        (by rw [one_pow]; exact hhi)
      have h4 : ∑ j ∈ st.V, (g j - gradPhi A st j) * h j = - dPhi A st h := by
        rw [dPhi_eq A st h hsupp]
        simp only [sub_mul, sum_sub_distrib, h2, zero_sub]
      rw [h4, abs_neg, mul_one] at h3
      exact h3
    · have h1 := abs_le.1 (hess_close A st g H hn ha h hsupp)
      rw [Hp_quad st H h hsupp, ← hS] at negh
      rw [← hS] at h1
      have h5 : epsA n * S ≤ eta n / 4 * S := mul_le_mul_of_nonneg_right hε4 hS0
      have h6 : eta n * (1 / 4) ≤ eta n * S := mul_le_mul_of_nonneg_left hlo hη.le
      linarith [h1.2]

/-! ### No rows: the derivatives are explicit -/

lemma L_const (A : Matrix (Fin 0) (Fin n) ℝ) (st : St 0 n) (y : Fin n → ℝ) :
    L A { st with x := y } = L A st := by
  have e : M A { st with x := y } = M A st := by
    unfold M W B
    simp only [univ_eq_empty, filter_empty, sum_empty]
    rfl
  unfold L
  rw [e]

lemma L_le_one (A : Matrix (Fin 0) (Fin n) ℝ) (st : St 0 n) (hn : 17 ≤ n) : L A st ≤ 1 := by
  unfold L
  split_ifs
  · exact zero_le_one
  refine Real.sSup_le ?_ zero_le_one
  rintro ρ ⟨v, _, hv, rfl⟩
  have e : M A st = eta n • vecMulVec (oneV st) (oneV st) := by
    unfold M W B
    simp
  have q : v ⬝ᵥ (M A st *ᵥ v) = eta n * (oneV st ⬝ᵥ v) ^ 2 := by
    rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have : vecMulVec (oneV st) (oneV st) *ᵥ v = (oneV st ⬝ᵥ v) • oneV st := by
      funext j
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm v, pow_two]
  rw [q]
  have h1 := sum_mul_sq_le_sq_mul_sq univ (oneV st) v
  have h2 : ∑ j, oneV st j ^ 2 ≤ n := by
    have : ∀ j ∈ (univ : Finset (Fin n)), oneV st j ^ 2 ≤ 1 := fun j _ => by
      unfold oneV; split_ifs <;> norm_num
    refine (sum_le_sum this).trans (le_of_eq ?_)
    simp
  rw [hv, mul_one] at h1
  have h3 : (oneV st ⬝ᵥ v) ^ 2 ≤ n := h1.trans h2
  have hn0 : (0 : ℝ) < n := by
    have : (17 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e1 : eta n = 1 / (16 * (n : ℝ)) := by unfold eta K; rfl
  rw [e1, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  linarith

lemma approx_zero (A : Matrix (Fin 0) (Fin n) ℝ) (st : St 0 n) (hn : 17 ≤ n) :
    Approx A st (fun j => -2 * eta n * st.x j)
      (Matrix.of fun j k : Fin n => if j = k then -2 * eta n else 0) := by
  have hε := (eps_facts hn).1.le
  have hphi : phiAt A st = fun y => -(eta n) * ∑ j, y j ^ 2 := by
    funext y
    unfold phiAt Phi
    rw [L_const, max_eq_right (by linarith [L_le_one A st hn])]
    ring
  have d1 : ∀ y h : Fin n → ℝ, fderiv ℝ (phiAt A st) y h = ∑ j, -2 * eta n * y j * h j := by
    intro y h
    have hd : HasFDerivAt (phiAt A st)
        (-(eta n) • ∑ j : Fin n, (2 * y j) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => ℝ) j) y := by
      rw [hphi]
      refine HasFDerivAt.const_mul ?_ _
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have := (hasFDerivAt_apply (𝕜 := ℝ) j y).pow 2
      refine this.congr_fderiv ?_
      simp
    rw [hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have grad : ∀ j ∈ st.V, gradPhi A st j = -2 * eta n * st.x j := by
    intro j hj
    unfold gradPhi dPhi
    rw [if_pos hj, d1]
    simp [Pi.single_apply]
  have hess : ∀ j ∈ st.V, ∀ k ∈ st.V, hessPhi A st j k = if j = k then -2 * eta n else 0 := by
    intro j hj k hk
    unfold hessPhi
    rw [if_pos ⟨hj, hk⟩]
    have e : (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1))
        = fun y => -2 * eta n * y k := by
      funext y
      rw [d1]
      simp [Pi.single_apply]
    rw [e]
    have hd : HasFDerivAt (fun y : Fin n → ℝ => -2 * eta n * y k)
        ((-2 * eta n) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) st.x :=
      (hasFDerivAt_apply (𝕜 := ℝ) k st.x).const_mul _
    rw [hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply]
    by_cases h : j = k
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  refine ⟨fun j _ k _ => by simp only [Matrix.of_apply, eq_comm], ?_, fun h hh => ?_⟩
  · rw [sum_eq_zero (fun j hj => by rw [grad j hj]; ring), Real.sqrt_zero]
    exact hε
  · rw [sum_eq_zero, Real.sqrt_zero]
    · exact mul_nonneg hε (Real.sqrt_nonneg _)
    intro j hj
    have : ((Matrix.of (fun j k : Fin n => if j = k then -2 * eta n else 0)
        - hessPhi A st) *ᵥ h) j = 0 := by
      unfold mulVec dotProduct
      refine sum_eq_zero fun k _ => ?_
      show ((Matrix.of (fun j k : Fin n => if j = k then -2 * eta n else 0)
        - hessPhi A st) j k) * h k = 0
      by_cases hk : k ∈ st.V
      · rw [Matrix.sub_apply, Matrix.of_apply, hess j hj k hk, sub_self, zero_mul]
      · rw [hh k hk, mul_zero]
    rw [this]; ring

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! The two programs run in the third virtual memory: `g1` forms `P` and `Q`, `g2` computes the
direction from `z`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P MatMulTimeLP Finset Matrix

variable {m n : ℕ}

/-! ### Addresses -/

def bx (m n : ℕ) : ℕ := 102 + m * n
def bV (m n : ℕ) : ℕ := bx m n + n
def bT (m n : ℕ) : ℕ := bV m n + n
def bc (m n : ℕ) : ℕ := bT m n + m * n
def br (m n : ℕ) : ℕ := bc m n + m
def bg (m n : ℕ) : ℕ := br m n + m + 1
def bH (m n : ℕ) : ℕ := bg m n + n
def bQ (m n : ℕ) : ℕ := bH m n + n * n
def bz (m n : ℕ) : ℕ := bQ m n + n * n
def bh (m n : ℕ) : ℕ := bz m n + n
def bE (m n : ℕ) : ℕ := bh m n + n
def rows (m n : ℕ) : ℕ := 3 * m + 1 + n
def bN (m n : ℕ) : ℕ := bE m n + rows m n * n
def bP (m n : ℕ) : ℕ := bN m n + rows m n
def bM (m n : ℕ) : ℕ := bP m n + n * n

lemma bases (m n : ℕ) : 102 ≤ bx m n ∧ bx m n ≤ bV m n ∧ bV m n ≤ bT m n ∧ bT m n ≤ bc m n ∧
    bc m n ≤ br m n ∧ br m n < bg m n ∧ bg m n ≤ bH m n ∧ bH m n ≤ bQ m n ∧
    bQ m n ≤ bz m n ∧ bz m n ≤ bh m n ∧ bh m n ≤ bE m n ∧ bE m n ≤ bN m n ∧
    bN m n ≤ bP m n ∧ bP m n ≤ bM m n := by
  unfold bM bP bN bE bh bz bQ bH bg br bc bT bV bx; omega

lemma cell_lt' {a b i j : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b := by
  have : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right _ hi
  have e : (i + 1) * b = i * b + b := by ring
  omega

lemma cell_inj' {w i j i' j' : ℕ} (hj : j < w) (hj' : j' < w) (h : i * w + j = i' * w + j') :
    i = i' ∧ j = j' := by
  have hw : 0 < w := by omega
  have d : ∀ a b, b < w → (a * w + b) / w = a := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hb, Nat.zero_add]
  have e1 : i = i' := by rw [← d i j hj, h, d i' j' hj']
  subst e1
  exact ⟨rfl, by omega⟩

/-! ### The invariants -/

/-- The index registers set up by `g1`. -/
structure Idx (m n : ℕ) (N : ℕ → ℕ) : Prop where
  i0 : N 0 = 0
  i1 : N 1 = 1
  i2 : N 2 = m
  i3 : N 3 = n
  i10 : N 10 = 102
  i11 : N 11 = bx m n
  i12 : N 12 = bV m n
  i13 : N 13 = bT m n
  i14 : N 14 = bc m n
  i15 : N 15 = br m n
  i16 : N 16 = bg m n
  i17 : N 17 = bH m n
  i18 : N 18 = bQ m n
  i19 : N 19 = bz m n
  i20 : N 20 = bh m n
  i21 : N 21 = bE m n
  i22 : N 22 = bN m n
  i23 : N 23 = rows m n
  i24 : N 24 = bP m n
  i25 : N 25 = bM m n
  i26 : N 26 = m + m
  i27 : N 27 = 3 * m
  i28 : N 28 = 3 * m + 1

lemma Idx.congr {N N' : ℕ → ℕ} (h : Idx m n N) (e : ∀ x < 30, N' x = N x) : Idx m n N' := by
  obtain ⟨a, b, c, d, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
    f17, f18, f19⟩ := h
  constructor <;> rw [e _ (by decide)] <;> assumption

structure Const (n : ℕ) (R : ℕ → ℝ) : Prop where
  c0 : R 10 = 0
  c1 : R 11 = 1
  cm1 : R 12 = -1
  c256 : R 13 = 256
  c8192 : R 14 = 8192
  c192 : R 15 = 192
  ceta : R 16 = eta n
  c2 : R 17 = 2
  cm2eta : R 18 = -2 * eta n

structure Inp3 (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (R : ℕ → ℝ) : Prop where
  a : ∀ (i : Fin m) (j : Fin n), R (102 + i * n + j) = A i j
  x : ∀ j : Fin n, R (bx m n + j) = st.x j
  V : ∀ j : Fin n, R (bV m n + j) = vind st j
  T : ∀ (i : Fin m) (j : Fin n), R (bT m n + i * n + j) = if j ∈ st.T i then 1 else 0
  c : ∀ i : Fin m, R (bc m n + i) = st.c i
  r : ∀ i : Fin m, R (br m n + i) = st.r i

structure Base (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (R : ℕ → ℝ) : Prop where
  inp : Inp3 A st R
  con : Const n R

variable {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n}

lemma Base.congr {R R' : ℕ → ℝ} (h : Base A st R)
    (e : ∀ a, (10 ≤ a ∧ a < 20) ∨ (102 ≤ a ∧ a < bg m n) → R' a = R a) : Base A st R' := by
  obtain ⟨⟨ha, hx, hV, hT, hc, hr⟩, ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩⟩ := h
  have bs := bases m n
  have inp : ∀ a, 102 ≤ a → a < bg m n → R' a = R a := fun a x y => e a (Or.inr ⟨x, y⟩)
  have glo : ∀ a, 10 ≤ a → a < 20 → R' a = R a := fun a x y => e a (Or.inl ⟨x, y⟩)
  refine ⟨⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := cell_lt' i.isLt j.isLt
    rw [inp _ (by omega) (by unfold bg br bc bT bV bx; omega), ha]
  · have := j.isLt
    rw [inp _ (by omega) (by unfold bg br bc bT bV; omega), hx]
  · have := j.isLt
    rw [inp _ (by omega) (by unfold bg br bc bT; omega), hV]
  · have := cell_lt' i.isLt j.isLt
    rw [inp _ (by omega) (by unfold bg br bc; omega), hT]
  · have := i.isLt
    rw [inp _ (by omega) (by unfold bg br; omega), hc]
  · have := i.isLt
    rw [inp _ (by omega) (by unfold bg; omega), hr]
  all_goals rw [glo _ (by decide) (by decide)]; assumption

/-- Registers which the loops may clobber. -/
abbrev Reg (a : ℕ) : Prop := 20 ≤ a ∧ a < 100

/-! ### Loop rules -/

/-- A counting loop whose iteration `i` rewrites the cells `t i j`, `j < L`. -/
theorem H_mapRow {c bnd K L r : ℕ} {body : Stmt} (t : ℕ → ℕ → ℕ) (val : ℕ → ℕ → ℝ)
    (hc : 1 < c) (hb : bnd < c) (m0 : Mem) (h0 : m0.N 0 = 0) (h1 : m0.N 1 = 1)
    (hK : m0.N bnd = K)
    (tinj : ∀ i < K, ∀ j < L, ∀ i' < K, ∀ j' < L, t i j = t i' j' → i = i')
    (tW : ∀ i < K, ∀ j < L, ¬ Reg (t i j))
    (hbody : ∀ i, i < K → ∀ m1 : Mem, m1.N c = i → (∀ x < c, m1.N x = m0.N x) →
      (∀ a, ¬ Reg a → (∀ i' < i, ∀ j < L, a ≠ t i' j) → m1.R a = m0.R a) →
      H body m1 (fun m2 => (∀ j < L, m2.R (t i j) = val i j) ∧
        (∀ a, ¬ Reg a → (∀ j < L, a ≠ t i j) → m2.R a = m1.R a) ∧ ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m0 (fun m' => (∀ i < K, ∀ j < L, m'.R (t i j) = val i j) ∧
      (∀ a, ¬ Reg a → (∀ i < K, ∀ j < L, a ≠ t i j) → m'.R a = m0.R a) ∧
      ∀ x < c, m'.N x = m0.N x) (K * r) := by
  refine (H_forR (fun k R => (∀ i < k, ∀ j < L, R (t i j) = val i j) ∧
    (∀ a, ¬ Reg a → (∀ i < k, ∀ j < L, a ≠ t i j) → R a = m0.R a)) hc hb m0 h0 h1 hK
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ (fun i hi m1 hJ hck hN => ?_)).mono
    (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
  obtain ⟨J1, J2⟩ := hJ
  refine (hbody i hi m1 hck hN J2).mono (fun m2 h => ?_) le_rfl
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨⟨fun i' hi' j hj => ?_, fun a ha hne => ?_⟩, e3⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
    · rw [e2 _ (tW i' (h.trans hi) j hj) (fun j' hj' e => ?_), J1 i' h j hj]
      have := tinj i' (h.trans hi) j hj i hi j' hj' e
      omega
    · subst h; exact e1 j hj
  · rw [e2 a ha (fun j hj => hne i (Nat.lt_succ_self _) j hj)]
    exact J2 a ha (fun i' hi' j hj => hne i' (Nat.lt_succ_of_lt hi') j hj)

/-- An accumulation loop. -/
theorem H_sum {c bnd K r : ℕ} {body : Stmt} (acc : ℕ) (hacc : Reg acc) (f : ℕ → ℝ)
    (hc : 1 < c) (hb : bnd < c) (m0 : Mem) (h0 : m0.N 0 = 0) (h1 : m0.N 1 = 1)
    (hK : m0.N bnd = K) (hz : m0.R acc = 0)
    (hbody : ∀ i, i < K → ∀ m1 : Mem, m1.N c = i → (∀ x < c, m1.N x = m0.N x) →
      (∀ a, ¬ Reg a → m1.R a = m0.R a) →
      H body m1 (fun m2 => m2.R acc = m1.R acc + f i ∧
        (∀ a, ¬ Reg a → m2.R a = m1.R a) ∧ ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m0 (fun m' => m'.R acc = ∑ i ∈ range K, f i ∧
      (∀ a, ¬ Reg a → m'.R a = m0.R a) ∧ ∀ x < c, m'.N x = m0.N x) (K * r) := by
  refine (H_forR (fun k R => R acc = ∑ i ∈ range k, f i ∧ (∀ a, ¬ Reg a → R a = m0.R a))
    hc hb m0 h0 h1 hK ⟨by simpa using hz, fun _ _ => rfl⟩ (fun i hi m1 hJ hck hN => ?_)).mono
    (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
  obtain ⟨J1, J2⟩ := hJ
  refine (hbody i hi m1 hck hN J2).mono (fun m2 h => ?_) le_rfl
  obtain ⟨e1, e2, e3⟩ := h
  exact ⟨⟨by rw [e1, J1, sum_range_succ], fun a ha => by rw [e2 a ha, J2 a ha]⟩, e3⟩

/-! ### Setup -/

def idxS : Stmt :=
  .seq (mulN 4 2 3 40) (.seq (mulN 5 3 3 40)
  (.seq (RAM.block [.nconst 10 102, .nadd 11 10 4, .nadd 12 11 3, .nadd 13 12 3, .nadd 14 13 4,
    .nadd 15 14 2, .nadd 6 15 2, .nadd 16 6 1, .nadd 17 16 3, .nadd 18 17 5, .nadd 19 18 5,
    .nadd 20 19 3, .nadd 21 20 3, .nadd 26 2 2, .nadd 27 26 2, .nadd 28 27 1, .nadd 23 28 3])
  (.seq (mulN 7 23 3 40) (RAM.block [.nadd 22 21 7, .nadd 24 22 23, .nadd 25 24 5]))))

def conS : Stmt :=
  RAM.block [.rconst 10 0, .rconst 11 1, .rconst 12 (-1), .rconst 13 256, .rconst 14 8192,
    .rconst 15 192, .rconst 17 2, .nconst 31 101, .rload 20 31, .rconst 19 16, .rmul 19 19 20,
    .rdiv 16 11 19, .rmul 18 17 16, .rsub 18 10 18]

lemma H_mulN {d a b c : ℕ} (m0 : Mem) (hz : m0.N 0 = 0) (ho : m0.N 1 = 1)
    (hd : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c)
    (hc : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ a ∧ c ≠ b) :
    H (mulN d a b c) m0 (fun m' => m'.R = m0.R ∧ m'.N d = m0.N a * m0.N b ∧
      ∀ x, x ≠ d → x ≠ c → m'.N x = m0.N x) 0 := by
  obtain ⟨m1, t, k, he, _, hk, h⟩ := Hoare.mulN (d := d) (a := a) (b := b) (c := c) m0 hz ho hd hc
  refine ⟨m1, t, k, he, hk, ?_, ?_, fun x x1 x2 => ?_⟩
  · rw [h]; rfl
  · rw [h]; simp [Mem.setN, Function.update_apply, hd.2.2.2.2]
  · rw [h]; simp [Mem.setN, Function.update_apply, x1, x2]

lemma idxS_spec (m n : ℕ) (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hm : m0.N 2 = m)
    (hn : m0.N 3 = n) : H idxS m0 (fun m' => Idx m n m'.N ∧ m'.R = m0.R) 0 := by
  have h1 := H_mulN (d := 4) (a := 2) (b := 3) (c := 40) m0 z o (by decide) (by decide)
  refine (H.seq (r2 := 0) h1 (fun m1 ⟨R1, v1, f1⟩ => ?_)).mono (fun _ h => h) (by decide)
  have z1 : m1.N 0 = 0 := by rw [f1 0 (by decide) (by decide), z]
  have o1 : m1.N 1 = 1 := by rw [f1 1 (by decide) (by decide), o]
  have h2 := H_mulN (d := 5) (a := 3) (b := 3) (c := 40) m1 z1 o1 (by decide) (by decide)
  refine (H.seq (r2 := 0) h2 (fun m2 ⟨R2, v2, f2⟩ => ?_)).mono (fun _ h => h) (by decide)
  have a0 : m2.N 0 = 0 := by rw [f2 0 (by decide) (by decide), z1]
  have a1 : m2.N 1 = 1 := by rw [f2 1 (by decide) (by decide), o1]
  have a2 : m2.N 2 = m := by
    rw [f2 2 (by decide) (by decide), f1 2 (by decide) (by decide), hm]
  have a3 : m2.N 3 = n := by
    rw [f2 3 (by decide) (by decide), f1 3 (by decide) (by decide), hn]
  have a4 : m2.N 4 = m * n := by rw [f2 4 (by decide) (by decide), v1, hm, hn]
  have a5 : m2.N 5 = n * n := by rw [v2, f1 3 (by decide) (by decide), hn]
  have R12 : m2.R = m0.R := by rw [R2, R1]
  have h3 : H (RAM.block [.nconst 10 102, .nadd 11 10 4, .nadd 12 11 3, .nadd 13 12 3,
      .nadd 14 13 4, .nadd 15 14 2, .nadd 6 15 2, .nadd 16 6 1, .nadd 17 16 3, .nadd 18 17 5,
      .nadd 19 18 5, .nadd 20 19 3, .nadd 21 20 3, .nadd 26 2 2, .nadd 27 26 2, .nadd 28 27 1,
      .nadd 23 28 3]) m2 (fun m3 => m3.R = m0.R ∧ m3.N 0 = 0 ∧ m3.N 1 = 1 ∧ m3.N 2 = m ∧
        m3.N 3 = n ∧ m3.N 5 = n * n ∧ m3.N 10 = 102 ∧ m3.N 11 = bx m n ∧ m3.N 12 = bV m n ∧
        m3.N 13 = bT m n ∧ m3.N 14 = bc m n ∧ m3.N 15 = br m n ∧ m3.N 16 = bg m n ∧
        m3.N 17 = bH m n ∧ m3.N 18 = bQ m n ∧ m3.N 19 = bz m n ∧ m3.N 20 = bh m n ∧
        m3.N 21 = bE m n ∧ m3.N 23 = rows m n ∧ m3.N 26 = m + m ∧ m3.N 27 = 3 * m ∧
        m3.N 28 = 3 * m + 1) 0 := by
    apply H.block
    simp only [effs, List.foldl, Op.eff]
    refine ⟨R12, ?_⟩
    simp only [Function.update_apply, Nat.reduceEqDiff, ite_true, ite_false, if_true, if_false,
      a0, a1, a2, a3, a4, a5, bE, bh, bz, bQ, bH, bg, br, bc, bT, bV, bx, rows, true_and]
    omega
  refine (H.seq (r2 := 0) h3 (fun m3 h => ?_)).mono (fun _ h => h) (by decide)
  obtain ⟨R3, c0, c1, c2, c3, c5, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21,
    c23, c26, c27, c28⟩ := h
  have h4 := H_mulN (d := 7) (a := 23) (b := 3) (c := 40) m3 c0 c1 (by decide) (by decide)
  refine (H.seq (r2 := 0) h4 (fun m4 ⟨R4, v4, f4⟩ => ?_)).mono (fun _ h => h) (by decide)
  rw [c23, c3] at v4
  apply H.block
  simp only [effs, List.foldl, Op.eff]
  have k : ∀ x, x ≠ 7 → x ≠ 40 → x ≠ 22 → x ≠ 24 → x ≠ 25 →
      Function.update (Function.update (Function.update m4.N 22 (m4.N 21 + m4.N 7)) 24
        (Function.update m4.N 22 (m4.N 21 + m4.N 7) 22
          + Function.update m4.N 22 (m4.N 21 + m4.N 7) 23)) 25
        (Function.update (Function.update m4.N 22 (m4.N 21 + m4.N 7)) 24
          (Function.update m4.N 22 (m4.N 21 + m4.N 7) 22
            + Function.update m4.N 22 (m4.N 21 + m4.N 7) 23) 24
          + Function.update (Function.update m4.N 22 (m4.N 21 + m4.N 7)) 24
            (Function.update m4.N 22 (m4.N 21 + m4.N 7) 22
              + Function.update m4.N 22 (m4.N 21 + m4.N 7) 23) 5) x = m3.N x := by
    intro x x1 x2 x3 x4 x5
    rw [Function.update_of_ne x5, Function.update_of_ne x4, Function.update_of_ne x3, f4 x x1 x2]
  have e21 : m4.N 21 = bE m n := by rw [f4 21 (by decide) (by decide), c21]
  have e23 : m4.N 23 = rows m n := by rw [f4 23 (by decide) (by decide), c23]
  have e5 : m4.N 5 = n * n := by rw [f4 5 (by decide) (by decide), c5]
  refine ⟨?_, by rw [R4, R3]⟩
  constructor
  all_goals first
    | (rw [k _ (by decide) (by decide) (by decide) (by decide) (by decide)]; assumption)
    | (simp [Function.update_apply, v4, e21, e23, e5, bM, bP, bN])

lemma conS_spec (n : ℕ) (m0 : Mem) (hR : m0.R 101 = n) :
    H conS m0 (fun m' => Const n m'.R ∧ (∀ a, ¬ (10 ≤ a ∧ a < 21) → m'.R a = m0.R a) ∧
      ∀ x < 30, m'.N x = m0.N x) 4 := by
  refine (H.block (Q := fun m' => Const n m'.R ∧
      (∀ a, ¬ (10 ≤ a ∧ a < 21) → m'.R a = m0.R a) ∧ ∀ x < 30, m'.N x = m0.N x) ?_).mono
    (fun _ h => h) (by simp [costs, Op.cost])
  simp only [effs, List.foldl, Op.eff]
  refine ⟨?_, fun a ha => ?_, fun x hx => ?_⟩
  · have e : eta n = 1 / (16 * (n : ℝ)) := by unfold eta K; rfl
    constructor <;> simp [Function.update_apply, hR, e]
  · simp (disch := omega) only [Function.update_of_ne]
  · simp (disch := omega) only [Function.update_of_ne]

/-! ### The case without rows -/

def zeroS : Stmt :=
  .seq (forN 50 3 (code [.load 30 ⟨11, 0, 0, 50⟩, .mul 31 18 30, .store ⟨16, 0, 0, 50⟩ 31]))
  (.seq (forN 50 3 (forN 51 3 (code [.store ⟨17, 50, 3, 51⟩ 10])))
    (forN 50 3 (code [.store ⟨17, 50, 3, 50⟩ 18])))

lemma zeroS_spec (m n : ℕ) (m0 : Mem) (hI : Idx m n m0.N) (hC : Const n m0.R) :
    H zeroS m0 (fun m' => (∀ j < n, m'.R (bg m n + j) = -2 * eta n * m0.R (bx m n + j)) ∧
      (∀ j < n, ∀ k < n, m'.R (bH m n + j * n + k) = if j = k then -2 * eta n else 0) ∧
      (∀ a, ¬ Reg a → ¬ (bg m n ≤ a ∧ a < bQ m n) → m'.R a = m0.R a) ∧
      ∀ x < 30, m'.N x = m0.N x) (n * 1 + (n * (n * 0) + n * 0)) := by
  have bs := bases m n
  have Hg : bH m n = bg m n + n := rfl
  have HQ : bQ m n = bH m n + n * n := rfl
  have A1 := H_map1 (c := 50) (bnd := 3) (K := n) (r := 1)
    (body := code [.load 30 ⟨11, 0, 0, 50⟩, .mul 31 18 30, .store ⟨16, 0, 0, 50⟩ 31])
    (fun j => bg m n + j) (fun j => -2 * eta n * m0.R (bx m n + j)) Reg (by decide) (by decide)
    m0 hI.i0 hI.i1 hI.i3 (fun i _ j _ h => by omega) (fun i hi => by unfold Reg; omega)
    (fun j hj m1 hc hN hF => by
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI.i0])
        (by rw [hN 1 (by decide), hI.i1]) (by simp [cost, RI.cost]) (by decide) (fun m2 R2 N2 => ?_)
      have e1 : Ad.val ⟨11, 0, 0, 50⟩ m1.N = bx m n + j := by
        simp [Ad.val, hN 11 (by decide), hN 0 (by decide), hI.i0, hI.i11, hc]
      have e2 : Ad.val ⟨16, 0, 0, 50⟩ m1.N = bg m n + j := by
        simp [Ad.val, hN 16 (by decide), hN 0 (by decide), hI.i0, hI.i16, hc]
      have x1 : m1.R (bx m n + j) = m0.R (bx m n + j) :=
        hF _ (by unfold Reg; omega) (fun i hi => by unfold bg br bc bT bV; omega)
      have c18 : m1.R 18 = -2 * eta n := by
        rw [hF 18 (by unfold Reg; omega) (fun i hi => by omega), hC.cm2eta]
      refine ⟨?_, fun a ha hne => ?_, fun x hx => N2 x (by omega)⟩
      · rw [R2]
        simp only [run, List.foldl, RI.sem, e1, e2]
        simp (disch := omega) [Function.update_apply, x1, c18]
      · rw [R2]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl <;> simp only [RI.dst, e2] <;> omega)
  refine H.seq A1 (fun m1 ⟨V1, F1, N1⟩ => ?_)
  have hI1 : Idx m n m1.N := hI.congr (fun x hx => N1 x (by omega))
  have c10 : m1.R 10 = 0 := by
    rw [F1 10 (by unfold Reg; omega) (fun i hi => by omega), hC.c0]
  have c18 : m1.R 18 = -2 * eta n := by
    rw [F1 18 (by unfold Reg; omega) (fun i hi => by omega), hC.cm2eta]
  have A2 := H_map2 (ci := 50) (cj := 51) (bi := 3) (bj := 3) (K := n) (L := n) (r := 0)
    (body := code [.store ⟨17, 50, 3, 51⟩ 10])
    (fun j k => bH m n + j * n + k) (fun _ _ => (0 : ℝ)) Reg (by decide) (by decide) (by decide)
    (by decide) m1 hI1.i0 hI1.i1 hI1.i3 hI1.i3
    (fun i _ j hj i' _ j' hj' h => cell_inj' hj hj' (by omega))
    (fun i _ j _ => by unfold Reg; omega)
    (fun j hj k hk m2 hc1 hc2 hN hF => by
      refine H_codeK (c := 51) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI1.i0])
        (by rw [hN 1 (by decide), hI1.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m3 R3 N3 => ?_)
      have e : Ad.val ⟨17, 50, 3, 51⟩ m2.N = bH m n + j * n + k := by
        simp [Ad.val, hN 17 (by decide), hN 3 (by decide), hI1.i3, hI1.i17, hc1, hc2]
      have z : m2.R 10 = 0 := by
        rw [hF 10 (by unfold Reg; omega) (fun a _ b _ _ => by omega), c10]
      refine ⟨?_, fun a ha hne => ?_, fun x hx => N3 x (by omega)⟩
      · rw [R3]
        simp only [run, List.foldl, RI.sem, e, z, Function.update_self]
      · rw [R3]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        rw [List.mem_singleton] at hy
        subst hy; simp only [RI.dst, e]; exact hne)
  refine H.seq A2 (fun m2 ⟨V2, F2, N2⟩ => ?_)
  have hI2 : Idx m n m2.N := hI1.congr (fun x hx => N2 x (by omega))
  have c18' : m2.R 18 = -2 * eta n := by
    rw [F2 18 (by unfold Reg; omega) (fun a _ b _ => by omega), c18]
  have A3 := H_map1 (c := 50) (bnd := 3) (K := n) (r := 0)
    (body := code [.store ⟨17, 50, 3, 50⟩ 18])
    (fun j => bH m n + j * n + j) (fun _ => -2 * eta n) Reg (by decide) (by decide)
    m2 hI2.i0 hI2.i1 hI2.i3
    (fun i hi j hj h => (cell_inj' hi hj (by omega)).1)
    (fun i hi => by unfold Reg; omega)
    (fun j hj m3 hc hN hF => by
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ?_)
      have e : Ad.val ⟨17, 50, 3, 50⟩ m3.N = bH m n + j * n + j := by
        simp [Ad.val, hN 17 (by decide), hN 3 (by decide), hI2.i3, hI2.i17, hc]
      have z : m3.R 18 = -2 * eta n := by
        rw [hF 18 (by unfold Reg; omega) (fun a _ => by omega), c18']
      refine ⟨?_, fun a ha hne => ?_, fun x hx => N4 x (by omega)⟩
      · rw [R4]
        simp only [run, List.foldl, RI.sem, e, z, Function.update_self]
      · rw [R4]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        rw [List.mem_singleton] at hy
        subst hy; simp only [RI.dst, e]; exact hne)
  refine A3.mono (fun m3 ⟨V3, F3, N3⟩ => ⟨?_, ?_, ?_, ?_⟩) le_rfl
  · intro j hj
    rw [F3 _ (by unfold Reg; omega) (fun a _ => by omega),
      F2 _ (by unfold Reg; omega) (fun a _ b _ => by omega), V1 j hj]
  · intro j hj k hk
    by_cases h : j = k
    · subst h; rw [if_pos rfl, V3 j hj]
    · rw [if_neg h, F3 _ (by unfold Reg; omega) (fun a ha e => ?_), V2 j hj k hk]
      have := cell_inj' hk ha (show j * n + k = a * n + a by omega)
      omega
  · intro a ha hne
    have c1 : ∀ i < n, ∀ k < n, a ≠ bH m n + i * n + k := fun i hi k hk e => by
      have := cell_lt' hi hk
      omega
    rw [F3 a ha (fun i hi => c1 i hi i hi), F2 a ha c1, F1 a ha (fun i hi e => by omega)]
  · intro x hx
    rw [N3 x (by omega), N2 x (by omega), N1 x (by omega)]

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! The rows of the constraint matrix `E`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P MatMulTimeLP Finset Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n}

open Classical
attribute [local irreducible] Ad.val

/-- `b i j`, `ℕ`-indexed. -/
noncomputable def bn (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : ℕ) : ℝ :=
  ext (VecBalPoly.b A st i) j

noncomputable def xn (st : St m n) (j : ℕ) : ℝ := ext st.x j

noncomputable def vn (st : St m n) (j : ℕ) : ℝ := ext (vind st) j

lemma Base.abT {R : ℕ → ℝ} (h : Base A st R) (i : Fin m) (j : ℕ) (hj : j < n) :
    R (102 + i * n + j) * R (bT m n + i * n + j) = bn A st i j := by
  have h1 := h.inp.a i ⟨j, hj⟩
  have h2 := h.inp.T i ⟨j, hj⟩
  simp only at h1 h2
  rw [h1, h2]
  unfold bn ext VecBalPoly.b
  rw [dif_pos hj]
  split_ifs <;> simp

lemma Base.xx {R : ℕ → ℝ} (h : Base A st R) (j : ℕ) (hj : j < n) :
    R (bx m n + j) = xn st j := by
  rw [h.inp.x ⟨j, hj⟩]; simp [xn, ext, hj]

lemma Base.vv {R : ℕ → ℝ} (h : Base A st R) (j : ℕ) (hj : j < n) :
    R (bV m n + j) = vn st j := by
  rw [h.inp.V ⟨j, hj⟩]; simp [vn, ext, hj]

lemma sum_ext (T : Finset (Fin n)) (f : Fin n → ℝ) (g : ℕ → ℝ)
    (h : ∀ j : Fin n, g j = if j ∈ T then f j else 0) :
    ∑ j ∈ range n, g j = ∑ j ∈ T, f j := by
  rw [← Fin.sum_univ_eq_sum_range g n]
  simp only [h]
  rw [sum_ite_mem, univ_inter]

lemma bn_fin (i : Fin m) (j : Fin n) :
    bn A st i j = if j ∈ st.T i then A i j else 0 := by
  simp [bn, VecBalPoly.b]

lemma sum_q (i : Fin m) : ∑ j ∈ range n, bn A st i j * bn A st i j = q A st i := by
  unfold VecBalPoly.q
  refine sum_ext _ _ _ (fun j => ?_)
  rw [bn_fin]; split_ifs <;> ring

lemma sum_d (i : Fin m) : st.c i + ∑ j ∈ range n, bn A st i j * xn st j = VecBalPoly.d A st i := by
  unfold VecBalPoly.d
  congr 1
  refine sum_ext _ _ _ (fun j => ?_)
  rw [bn_fin]; simp only [xn, ext_fin]; split_ifs <;> ring

lemma sum_G (i : Fin m) : ∑ j ∈ range n, bn A st i j * bn A st i j * (1 - xn st j * xn st j)
    = VecBalPoly.G A st i := by
  unfold VecBalPoly.G
  refine sum_ext _ _ _ (fun j => ?_)
  rw [bn_fin]; simp only [xn, ext_fin]; split_ifs <;> ring

/-! ### Large rows -/

def qstep : List RI :=
  [.load 31 ⟨10, 50, 3, 51⟩, .load 32 ⟨13, 50, 3, 51⟩, .mul 33 31 32, .mul 34 33 33, .add 30 30 34]

def lstep : List RI :=
  [.load 31 ⟨10, 50, 3, 51⟩, .load 32 ⟨13, 50, 3, 51⟩, .mul 33 31 32, .mul 36 35 33,
    .store ⟨21, 50, 3, 51⟩ 36]

def largeBody : Stmt :=
  .seq (code [.const 30 0]) (.seq (forN 51 3 (code qstep))
    (.seq (.ite (.rlt 13 30) (code [.const 35 1]) (code [.const 35 0])) (forN 51 3 (code lstep))))

def largeS : Stmt := forN 50 2 largeBody

lemma largeBody_spec (i : Fin m) (m1 : Mem) (hI : Idx m n m1.N) (hB : Base A st m1.R)
    (hc : m1.N 50 = i) :
    H largeBody m1 (fun m2 => (∀ j < n, m2.R (bE m n + i * n + j) = ext (rowL A st i) j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + i * n + j) → m2.R a = m1.R a) ∧
      ∀ x ≤ 50, m2.N x = m1.N x) (n * 3 + (1 + n * 2)) := by
  have bs := bases m n
  have s0 : H (code [.const 30 0]) m1 (fun m2 => m2.R 30 = 0 ∧
      (∀ a, a ≠ 30 → m2.R a = m1.R a) ∧ ∀ x < 100, m2.N x = m1.N x) 0 := by
    refine H_codeK (c := 50) (by simp [RI.ok]) hI.i0 hI.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m2 R2 N2 => ⟨?_, fun a ha => ?_, N2⟩)
    · rw [R2]; simp [run, RI.sem]
    · rw [R2]; simp [run, RI.sem, Function.update_of_ne ha]
  refine (H.seq (r2 := n * 3 + (1 + n * 2)) s0 (fun m2 ⟨z2, F2, N2⟩ => ?_)).mono (fun _ h => h)
    (by omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have hB2 : Base A st m2.R := hB.congr (fun a ha => F2 a (by omega))
  have c50 : m2.N 50 = i := by rw [N2 50 (by decide), hc]
  have s1 := H_sum (c := 51) (bnd := 3) (K := n) (r := 3) (body := code qstep) 30 (by decide)
    (fun j => bn A st i j * bn A st i j) (by decide) (by decide) m2 hI2.i0 hI2.i1 hI2.i3 z2
    (fun j hj m3 hcj hN hF => by
      have hB3 : Base A st m3.R := hB2.congr (fun a ha => hF a (by unfold Reg; omega))
      have e1 : Ad.val ⟨10, 50, 3, 51⟩ m3.N = 102 + i * n + j := by
        unfold Ad.val
        simp [hN 10 (by decide), hN 50 (by decide), hN 3 (by decide), hI2.i10, hI2.i3, c50, hcj]
      have e2 : Ad.val ⟨13, 50, 3, 51⟩ m3.N = bT m n + i * n + j := by
        unfold Ad.val
        simp [hN 13 (by decide), hN 50 (by decide), hN 3 (by decide), hI2.i13, hI2.i3, c50, hcj]
      have cl := cell_lt' i.isLt hj
      refine H_codeK (c := 51) (by simp [qstep, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [qstep, cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ?_)
      refine ⟨?_, fun a ha => ?_, fun x hx => N4 x (by omega)⟩
      · rw [R4, ← hB3.abT i j hj]
        simp (disch := omega) [qstep, run, List.foldl, RI.sem, e1, e2, Function.update_self,
          Function.update_of_ne]
      · rw [R4]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [qstep, List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> omega)
  refine H.seq s1 (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have hB3 : Base A st m3.R := hB2.congr (fun a ha => F3 a (by unfold Reg; omega))
  have c503 : m3.N 50 = i := by rw [N3 50 (by decide), c50]
  rw [sum_q] at v3
  -- the flag
  have s2 : H (.ite (.rlt 13 30) (code [.const 35 1]) (code [.const 35 0])) m3
      (fun m4 => m4.R 35 = (if IsLarge A st i then 1 else 0) ∧
        (∀ a, a ≠ 35 → m4.R a = m3.R a) ∧ ∀ x < 100, m4.N x = m3.N x) 1 := by
    have cc : (Cond.rlt 13 30).holds m3 ↔ IsLarge A st i := by
      simp only [Cond.holds, hB3.con.c256, v3, IsLarge, VecBalPoly.K]
      norm_num
    have f : ∀ q : ℚ, H (code [.const 35 q]) m3 (fun m4 => m4.R 35 = (q : ℝ) ∧
        (∀ a, a ≠ 35 → m4.R a = m3.R a) ∧ ∀ x < 100, m4.N x = m3.N x) 0 := by
      intro q
      refine H_codeK (c := 50) (by simp [RI.ok]) hI3.i0 hI3.i1 (by simp [cost, RI.cost])
        (by decide) (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, N4⟩)
      · rw [R4]; simp [run, RI.sem]
      · rw [R4]; simp [run, RI.sem, Function.update_of_ne ha]
    refine (H.ite (r := 0) (fun h => ?_) (fun h => ?_)).mono (fun _ h => h) (by simp [Cond.cost])
    · refine (f 1).mono (fun m4 q => ⟨by rw [q.1, if_pos (cc.1 h)]; simp, q.2⟩) le_rfl
    · refine (f 0).mono (fun m4 q => ⟨⟨by rw [q.1, if_neg (fun x => h (cc.2 x))]; simp, q.2⟩,
        by rw [q.2.2 0 (by decide), q.2.2 1 (by decide), hI3.i0, hI3.i1]; exact Nat.one_pos⟩) le_rfl
  refine H.seq s2 (fun m4 ⟨v4, F4, N4⟩ => ?_)
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  have hB4 : Base A st m4.R := hB3.congr (fun a ha => F4 a (by omega))
  have c504 : m4.N 50 = i := by rw [N4 50 (by decide), c503]
  have s3 := H_map1 (c := 51) (bnd := 3) (K := n) (r := 2) (body := code lstep)
    (fun j => bE m n + i * n + j) (fun j => ext (rowL A st i) j) (fun a => Reg a ∧ a ≠ 35)
    (by decide) (by decide)
    m4 hI4.i0 hI4.i1 hI4.i3 (fun a _ b _ h => by omega) (fun a _ => by unfold Reg; omega)
    (fun j hj m5 hcj hN hF => by
      have hF' : ∀ a, (10 ≤ a ∧ a < 20) ∨ (102 ≤ a ∧ a < bg m n) → m5.R a = m4.R a :=
        fun a ha => hF a (by unfold Reg; omega) (fun _ _ => by omega)
      have hF35 : m5.R 35 = m4.R 35 := hF 35 (by simp) (fun _ _ => by omega)
      have hB5 : Base A st m5.R := hB4.congr hF'
      have e1 : Ad.val ⟨10, 50, 3, 51⟩ m5.N = 102 + i * n + j := by
        unfold Ad.val
        simp [hN 10 (by decide), hN 50 (by decide), hN 3 (by decide), hI4.i10, hI4.i3, c504, hcj]
      have e2 : Ad.val ⟨13, 50, 3, 51⟩ m5.N = bT m n + i * n + j := by
        unfold Ad.val
        simp [hN 13 (by decide), hN 50 (by decide), hN 3 (by decide), hI4.i13, hI4.i3, c504, hcj]
      have e3 : Ad.val ⟨21, 50, 3, 51⟩ m5.N = bE m n + i * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 50 (by decide), hN 3 (by decide), hI4.i21, hI4.i3, c504, hcj]
      have cl := cell_lt' i.isLt hj
      have f35 : m5.R 35 = if IsLarge A st i then 1 else 0 := by
        rw [hF35, v4]
      refine H_codeK (c := 51) (by simp [lstep, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI4.i0])
        (by rw [hN 1 (by decide), hI4.i1]) (by simp [lstep, cost, RI.cost]) (by decide)
        (fun m6 R6 N6 => ?_)
      refine ⟨?_, fun a ha hne => ?_, fun x hx => N6 x (by omega)⟩
      · have : ext (rowL A st i) j = (if IsLarge A st i then 1 else 0) * bn A st i j := by
          unfold bn ext rowL
          rw [dif_pos hj, dif_pos hj]
          split_ifs <;> simp
        rw [R6, this, ← f35, ← hB5.abT i j hj]
        simp (disch := omega) [lstep, run, List.foldl, RI.sem, e1, e2, e3, Function.update_self,
          Function.update_of_ne]
      · rw [R6]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [lstep, List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e3] <;> omega)
  refine s3.mono (fun m5 ⟨v5, F5, N5⟩ => ⟨v5, fun a ha hne => ?_, fun x hx => ?_⟩) le_rfl
  · rw [F5 a (fun h => ha h.1) hne, F4 a (by unfold Reg at ha; omega), F3 a ha,
      F2 a (by unfold Reg at ha; omega)]
  · rw [N5 x (by omega), N4 x (by omega), N3 x (by omega), N2 x (by omega)]

/-! ### Medium rows -/

/-- The row register: `m + i` for `σ = true`, `2m + i` for `σ = false`. -/
def rb : Bool → ℕ
  | true => 2
  | false => 26

def rowOff (m : ℕ) : Bool → ℕ
  | true => m
  | false => m + m

def sgnS : Bool → ℕ → ℕ → ℕ → RI
  | true, d, a, z => .sub d a z
  | false, d, a, z => .sub d z a

lemma sgnS_sem (σ : Bool) (d a : ℕ) (N : ℕ → ℕ) (R : ℕ → ℝ) (hz : R 10 = 0) :
    (sgnS σ d a 10).sem N R = Function.update R d (sgn σ * R a) := by
  cases σ <;> simp [sgnS, RI.sem, sgn, hz]

def mstep : List RI :=
  [.load 31 ⟨10, 50, 3, 52⟩, .load 32 ⟨13, 50, 3, 52⟩, .mul 33 31 32, .mul 34 33 33, .add 23 23 34,
    .load 37 ⟨11, 0, 0, 52⟩, .mul 38 33 37, .add 21 21 38, .mul 39 37 37, .sub 40 11 39,
    .mul 41 34 40, .add 22 22 41]

lemma run_mstep (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 : ℕ) (e1 : Ad.val ⟨10, 50, 3, 52⟩ N = a1)
    (e2 : Ad.val ⟨13, 50, 3, 52⟩ N = a2) (e3 : Ad.val ⟨11, 0, 0, 52⟩ N = a3)
    (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) (h3 : 100 ≤ a3) (b xv : ℝ) (hb : R a1 * R a2 = b)
    (hx : R a3 = xv) (h11 : R 11 = 1) :
    run N mstep R 23 = R 23 + b * b ∧ run N mstep R 21 = R 21 + b * xv ∧
      run N mstep R 22 = R 22 + b * b * (1 - xv * xv) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    unfold mstep
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, e2, e3, Function.update_self,
        Function.update_of_ne, hb, hx, h11]
    rw [run_nil]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

def flagS : Stmt :=
  .seq (code [.const 35 0])
    (.ite (.rlt 10 23) (.ite (.rlt 13 23) .skip (.ite (.rlt 43 12) .skip (code [.const 35 1]))) .skip)

def usteps (σ : Bool) : List RI :=
  [sgnS σ 45 21 10, .sub 46 45 14, .load 42 ⟨15, 0, 0, 50⟩, .div 46 46 42, .mul 44 42 42,
    .mul 47 17 44, .div 48 22 47, .add 43 46 48, .add 43 43 15]

def wstep (σ : Bool) : List RI :=
  [.load 31 ⟨10, 50, 3, 52⟩, .load 32 ⟨13, 50, 3, 52⟩, .mul 33 31 32, sgnS σ 45 33 10,
    .div 46 45 42, .mul 34 33 33, .load 37 ⟨11, 0, 0, 52⟩, .mul 47 34 37, .div 48 47 44,
    .sub 46 46 48, .load 49 ⟨12, 0, 0, 52⟩, .mul 46 46 49, .mul 46 46 35,
    .store ⟨21, 51, 3, 52⟩ 46]

lemma run_usteps (σ : Bool) (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 : ℕ)
    (e1 : Ad.val ⟨15, 0, 0, 50⟩ N = a1) (h1 : 100 ≤ a1) (rv : ℝ) (hr : R a1 = rv)
    (h10 : R 10 = 0) :
    run N (usteps σ) R 23 = R 23 ∧
      run N (usteps σ) R 43
        = (sgn σ * R 21 - R 14) / rv + R 22 / (R 17 * (rv * rv)) + R 15 ∧
      run N (usteps σ) R 42 = rv ∧ run N (usteps σ) R 44 = rv * rv := by
  have e0 : usteps σ = sgnS σ 45 21 10 :: (usteps true).tail := by cases σ <;> rfl
  have s : (sgnS σ 45 21 10).sem N R = Function.update R 45 (sgn σ * R 21) :=
    sgnS_sem σ 45 21 N R h10
  rw [e0]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [run_cons, s]
    unfold usteps
    simp only [List.tail_cons]
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, Function.update_self, Function.update_of_ne,
        hr]
    rw [run_nil]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_wstep (σ : Bool) (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 a4 a5 : ℕ)
    (e1 : Ad.val ⟨10, 50, 3, 52⟩ N = a1) (e2 : Ad.val ⟨13, 50, 3, 52⟩ N = a2)
    (e3 : Ad.val ⟨11, 0, 0, 52⟩ N = a3) (e4 : Ad.val ⟨12, 0, 0, 52⟩ N = a4)
    (e5 : Ad.val ⟨21, 51, 3, 52⟩ N = a5)
    (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) (h3 : 100 ≤ a3) (h4 : 100 ≤ a4) (h5 : 100 ≤ a5)
    (b xv vv : ℝ) (hb : R a1 * R a2 = b) (hx : R a3 = xv) (hv : R a4 = vv) (h10 : R 10 = 0) :
    run N (wstep σ) R a5 = (sgn σ * b / R 42 - b * b * xv / R 44) * vv * R 35 := by
  have e0 : wstep σ = [.load 31 ⟨10, 50, 3, 52⟩, .load 32 ⟨13, 50, 3, 52⟩, .mul 33 31 32]
      ++ (sgnS σ 45 33 10 :: (wstep true).drop 4) := by cases σ <;> rfl
  have app : ∀ (l l' : List RI) (R : ℕ → ℝ), run N (l ++ l') R = run N l' (run N l R) := by
    intro l l' R; simp [run, List.foldl_append]
  set R1 := run N [.load 31 ⟨10, 50, 3, 52⟩, .load 32 ⟨13, 50, 3, 52⟩, .mul 33 31 32] R with hR1
  have f1 : R1 = Function.update (Function.update (Function.update R 31 (R a1)) 32 (R a2)) 33 b := by
    rw [hR1]
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self,
        Function.update_of_ne, hb]
    rw [run_nil]
  have s : (sgnS σ 45 33 10).sem N R1 = Function.update R1 45 (sgn σ * b) := by
    have z : R1 10 = 0 := by rw [f1]; simp [Function.update_of_ne, h10]
    have w : R1 33 = b := by rw [f1]; simp
    rw [sgnS_sem σ 45 33 N R1 z, w]
  rw [e0, app, ← hR1, run_cons, s, f1]
  unfold wstep
  simp only [List.drop_succ_cons, List.drop_zero]
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, e3, e4, e5, Function.update_self,
      Function.update_of_ne, hb, hx, hv]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

def medBody (σ : Bool) : Stmt :=
  .seq (RAM.block [.nadd 51 (rb σ) 50])
  (.seq (code [.const 23 0, .load 21 ⟨14, 0, 0, 50⟩, .const 22 0])
  (.seq (forN 52 3 (code mstep))
  (.seq (code (usteps σ))
  (.seq flagS (forN 52 3 (code (wstep σ)))))))

def medS (σ : Bool) : Stmt := forN 50 2 (medBody σ)

lemma flagS_spec (m1 : Mem) (h0 : m1.N 0 = 0) (h1 : m1.N 1 = 1) (c0 : m1.R 10 = 0)
    (cm : m1.R 12 = -1) (c2 : m1.R 13 = 256) (qv uv : ℝ) (hq : m1.R 23 = qv) (hu : m1.R 43 = uv) :
    H flagS m1 (fun m2 => m2.R 35 = (if (0 < qv ∧ qv ≤ 256) ∧ -1 ≤ uv then 1 else 0) ∧
      (∀ a, a ≠ 35 → m2.R a = m1.R a) ∧ ∀ x < 100, m2.N x = m1.N x) 3 := by
  have f : ∀ (q : ℚ) (m3 : Mem), m3.N 0 = 0 → m3.N 1 = 1 →
      H (code [.const 35 q]) m3 (fun m4 => m4.R 35 = (q : ℝ) ∧
        (∀ a, a ≠ 35 → m4.R a = m3.R a) ∧ ∀ x < 100, m4.N x = m3.N x) 0 := by
    intro q m3 a b
    refine H_codeK (c := 50) (by simp [RI.ok]) a b (by simp [cost, RI.cost])
      (by decide) (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, N4⟩)
    · rw [R4]; simp [run, RI.sem]
    · rw [R4]; simp [run, RI.sem, Function.update_of_ne ha]
  unfold flagS
  refine (H.seq (r2 := 3) (f 0 m1 h0 h1) (fun m2 ⟨v, F, N⟩ => ?_)).mono (fun _ h => h) (by omega)
  have a0 : m2.N 0 = 0 := by rw [N 0 (by decide), h0]
  have a1 : m2.N 1 = 1 := by rw [N 1 (by decide), h1]
  have jmp : m2.N 0 < m2.N 1 := by rw [a0, a1]; exact Nat.one_pos
  have r10 : m2.R 10 = 0 := by rw [F 10 (by decide), c0]
  have r12 : m2.R 12 = -1 := by rw [F 12 (by decide), cm]
  have r13 : m2.R 13 = 256 := by rw [F 13 (by decide), c2]
  have r23 : m2.R 23 = qv := by rw [F 23 (by decide), hq]
  have r43 : m2.R 43 = uv := by rw [F 43 (by decide), hu]
  have keep : ∀ (P : Prop) [Decidable P], ¬ P →
      (m2.R 35 = (if P then 1 else 0) ∧ (∀ a, a ≠ 35 → m2.R a = m1.R a) ∧
        ∀ x < 100, m2.N x = m1.N x) := by
    intro P _ hP
    exact ⟨by rw [v, if_neg hP]; simp, F, N⟩
  have c1 : (Cond.rlt 10 23).holds m2 ↔ 0 < qv := by simp only [Cond.holds, r10, r23]
  have c3 : (Cond.rlt 13 23).holds m2 ↔ 256 < qv := by simp only [Cond.holds, r13, r23]
  have c4 : (Cond.rlt 43 12).holds m2 ↔ uv < -1 := by simp only [Cond.holds, r43, r12]
  refine (H.ite (r := 2) (fun h => ?_) (fun h => ?_)).mono (fun _ h => h) (by simp [Cond.cost])
  · rw [c1] at h
    refine (H.ite (r := 1) (fun h' => ?_) (fun h' => ?_)).mono (fun _ h => h) (by simp [Cond.cost])
    · rw [c3] at h'
      exact H.skip (keep _ (fun p => absurd p.1.2 (not_le.2 h')))
    · rw [c3, not_lt] at h'
      refine (H.ite (r := 0) (fun h'' => ?_) (fun h'' => ?_)).mono
        (fun m3 q => ⟨q, ?_⟩) (by simp [Cond.cost])
      · rw [c4] at h''
        exact H.skip (keep _ (fun p => absurd p.2 (not_le.2 h'')))
      · rw [c4, not_lt] at h''
        refine (f 1 m2 a0 a1).mono (fun m3 q => ?_) le_rfl
        refine ⟨⟨by rw [q.1, if_pos ⟨⟨h, h'⟩, h''⟩]; simp, fun a ha => by rw [q.2.1 a ha, F a ha],
          fun x hx => by rw [q.2.2 x hx, N x hx]⟩, ?_⟩
        rw [q.2.2 0 (by decide), q.2.2 1 (by decide)]; exact jmp
      · rw [q.2.2 0 (by decide), q.2.2 1 (by decide), h0, h1]; exact Nat.one_pos
  · rw [c1] at h
    exact H.skip ⟨keep _ (fun p => h p.1.1), jmp⟩

lemma medBody_spec (σ : Bool) (i : Fin m) (m1 : Mem) (hI : Idx m n m1.N) (hB : Base A st m1.R)
    (hc : m1.N 50 = i) :
    H (medBody σ) m1 (fun m2 =>
      (∀ j < n, m2.R (bE m n + (rowOff m σ + i) * n + j) = ext (rowU A st i σ) j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + (rowOff m σ + i) * n + j) → m2.R a = m1.R a) ∧
      ∀ x ≤ 50, m2.N x = m1.N x) (n * 9 + (8 + (3 + n * 9))) := by
  have bs := bases m n
  unfold medBody
  have s00 : H (RAM.block [.nadd 51 (rb σ) 50]) m1 (fun m2 => m2.R = m1.R ∧
      m2.N 51 = rowOff m σ + i ∧ ∀ x, x ≠ 51 → m2.N x = m1.N x) 0 := by
    refine (H.block (Q := fun m2 => m2.R = m1.R ∧ m2.N 51 = rowOff m σ + i ∧
      ∀ x, x ≠ 51 → m2.N x = m1.N x) ⟨rfl, ?_, fun x hx => ?_⟩).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    · simp only [effs, List.foldl, Op.eff, Function.update_self]
      cases σ
      · simp only [rb, rowOff, hI.i26, hc]
      · simp only [rb, rowOff, hI.i2, hc]
    · simp [effs, Op.eff, Function.update_of_ne hx]
  refine (H.seq (r2 := n * 9 + (8 + (3 + n * 9))) s00 (fun m2 ⟨R2, v30, N2⟩ => ?_)).mono
    (fun _ h => h) (by omega)
  have hB2 : Base A st m2.R := R2 ▸ hB
  have c50 : m2.N 50 = i := by rw [N2 50 (by decide), hc]
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have s0 : H (code [.const 23 0, .load 21 ⟨14, 0, 0, 50⟩, .const 22 0]) m2 (fun m3 =>
      m3.R 23 = 0 ∧ m3.R 21 = st.c i ∧ m3.R 22 = 0 ∧
      (∀ a, ¬ Reg a → m3.R a = m2.R a) ∧ ∀ x < 100, m3.N x = m2.N x) 0 := by
    have e : Ad.val ⟨14, 0, 0, 50⟩ m2.N = bc m n + i := by
      unfold Ad.val; simp [hI2.i14, hI2.i0, c50]
    have hl := i.isLt
    refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI2.i0 hI2.i1 (by simp [cost, RI.cost])
      (by decide) (fun m3 R3 N3 => ⟨?_, ?_, ?_, fun a ha => ?_, N3⟩)
    · rw [R3]; simp [run, RI.sem, e]
    · rw [R3, ← hB2.inp.c i]
      simp (disch := omega) [run, RI.sem, e, Function.update_of_ne]
    · rw [R3]; simp [run, RI.sem, e]
    · rw [R3]
      refine run_frame _ _ _ _ (fun y hy => ?_)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      unfold Reg at ha
      rcases hy with rfl | rfl | rfl <;> simp only [RI.dst] <;> omega
  refine (H.seq (r2 := n * 9 + (8 + (3 + n * 9))) s0 (fun m3 ⟨q0, d0, G0, F3, N3⟩ => ?_)).mono
    (fun _ h => h) (by omega)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have hB3 : Base A st m3.R := hB2.congr (fun a ha => F3 a (by unfold Reg; omega))
  have c503 : m3.N 50 = i := by rw [N3 50 (by decide), c50]
  -- the three sums
  have s1 := H_forR (c := 52) (bnd := 3) (K := n) (r := 9) (body := code mstep)
    (fun k R => R 23 = ∑ j ∈ range k, bn A st i j * bn A st i j ∧
      R 21 = st.c i + ∑ j ∈ range k, bn A st i j * xn st j ∧
      R 22 = ∑ j ∈ range k, bn A st i j * bn A st i j * (1 - xn st j * xn st j) ∧
      ∀ a, ¬ Reg a → R a = m3.R a) (by decide) (by decide) m3 hI3.i0 hI3.i1 hI3.i3
    ⟨by simpa using q0, by simpa using d0, by simpa using G0, fun _ _ => rfl⟩
    (fun j hj m4 hJ hcj hN => by
      obtain ⟨jq, jd, jG, jF⟩ := hJ
      have hB4 : Base A st m4.R := hB3.congr (fun a ha => jF a (by unfold Reg; omega))
      have e1 : Ad.val ⟨10, 50, 3, 52⟩ m4.N = 102 + i * n + j := by
        unfold Ad.val
        simp [hN 10 (by decide), hN 50 (by decide), hN 3 (by decide), hI3.i10, hI3.i3, c503, hcj]
      have e2 : Ad.val ⟨13, 50, 3, 52⟩ m4.N = bT m n + i * n + j := by
        unfold Ad.val
        simp [hN 13 (by decide), hN 50 (by decide), hN 3 (by decide), hI3.i13, hI3.i3, c503, hcj]
      have e3 : Ad.val ⟨11, 0, 0, 52⟩ m4.N = bx m n + j := by
        unfold Ad.val
        simp [hN 11 (by decide), hN 0 (by decide), hI3.i11, hI3.i0, hcj]
      have cl := cell_lt' i.isLt hj
      refine H_codeK (c := 52) (by simp [mstep, RI.ok, Ad.ok])
        (by rw [hN 0 (by decide), hI3.i0]) (by rw [hN 1 (by decide), hI3.i1])
        (by simp [mstep, cost, RI.cost]) (by decide) (fun m5 R5 N5 => ?_)
      have xv : m4.R (bx m n + j) = xn st j := hB4.xx j hj
      obtain ⟨k1, k2, k3⟩ := run_mstep m4.N m4.R _ _ _ e1 e2 e3 (by omega) (by omega) (by omega)
        _ _ (hB4.abT i j hj) xv hB4.con.c1
      refine ⟨⟨?_, ?_, ?_, fun a ha => ?_⟩, fun x hx => N5 x (by omega)⟩
      · rw [R5, k1, jq, sum_range_succ]
      · rw [R5, k2, jd, sum_range_succ, add_assoc]
      · rw [R5, k3, jG, sum_range_succ]
      · rw [R5, ← jF a ha]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [mstep, List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [RI.dst] <;> omega)
  refine H.seq s1 (fun m4 ⟨⟨q4, d4, G4, F4⟩, N4⟩ => ?_)
  rw [sum_q] at q4
  rw [sum_d] at d4
  rw [sum_G] at G4
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  have hB4 : Base A st m4.R := hB3.congr (fun a ha => F4 a (by unfold Reg; omega))
  have c504 : m4.N 50 = i := by rw [N4 50 (by decide), c503]
  have hl := i.isLt
  have s2 : H (code (usteps σ)) m4 (fun m5 => m5.R 23 = q A st i ∧ m5.R 43 = u A st i σ ∧
      m5.R 42 = st.r i ∧ m5.R 44 = st.r i * st.r i ∧
      (∀ a, ¬ Reg a → m5.R a = m4.R a) ∧ ∀ x < 100, m5.N x = m4.N x) 8 := by
    have e : Ad.val ⟨15, 0, 0, 50⟩ m4.N = br m n + i := by
      unfold Ad.val; simp [hI4.i15, hI4.i0, c504]
    have hr : m4.R (br m n + i) = st.r i := hB4.inp.r i
    have h10 := hB4.con.c0
    obtain ⟨k1, k2, k3, k4⟩ := run_usteps σ m4.N m4.R _ e (by omega) _ hr h10
    refine H_codeK (c := 50)
      (by cases σ <;> simp [usteps, sgnS, RI.ok, Ad.ok]) hI4.i0 hI4.i1
      (by cases σ <;> simp [usteps, sgnS, cost, RI.cost]) (by decide)
      (fun m5 R5 N5 => ⟨?_, ?_, ?_, ?_, fun a ha => ?_, N5⟩)
    all_goals rw [R5]
    · rw [k1, q4]
    · rw [k2, d4, G4, hB4.con.c8192, hB4.con.c192, hB4.con.c2]
      unfold u VecBalPoly.K
      ring
    · exact k3
    · exact k4
    · refine run_frame _ _ _ _ (fun y hy => ?_)
      simp only [usteps, List.mem_cons, List.mem_nil_iff, or_false] at hy
      unfold Reg at ha
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases σ <;> simp only [sgnS, RI.dst] <;> omega
  refine H.seq s2 (fun m5 ⟨q5, u5, r5, rr5, F5, N5⟩ => ?_)
  have hI5 : Idx m n m5.N := hI4.congr (fun x hx => N5 x (by omega))
  have hB5 : Base A st m5.R := hB4.congr (fun a ha => F5 a (by unfold Reg; omega))
  have s3 : H flagS m5 (fun m6 =>
      m6.R 35 = (if IsMedium A st i ∧ -1 ≤ u A st i σ then 1 else 0) ∧
      m6.R 42 = st.r i ∧ m6.R 44 = st.r i * st.r i ∧
      (∀ a, ¬ Reg a → m6.R a = m5.R a) ∧ ∀ x < 100, m6.N x = m5.N x) 3 := by
    refine (flagS_spec m5 hI5.i0 hI5.i1 hB5.con.c0 hB5.con.cm1 hB5.con.c256 _ _ q5 u5).mono
      (fun m6 ⟨v, F, N⟩ => ⟨?_, by rw [F 42 (by decide), r5], by rw [F 44 (by decide), rr5],
        fun a ha => F a (by unfold Reg at ha; omega), N⟩) le_rfl
    rw [v]
    have : (IsMedium A st i ∧ -1 ≤ u A st i σ)
        ↔ ((0 < q A st i ∧ q A st i ≤ 256) ∧ -1 ≤ u A st i σ) := by
      unfold IsMedium VecBalPoly.K; norm_num
    simp only [this]
  refine H.seq s3 (fun m6 ⟨f6, r6, rr6, F6, N6⟩ => ?_)
  have hI6 : Idx m n m6.N := hI5.congr (fun x hx => N6 x (by omega))
  have hB6 : Base A st m6.R := hB5.congr (fun a ha => F6 a (by unfold Reg; omega))
  have c506 : m6.N 50 = i := by rw [N6 50 (by decide), N5 50 (by decide), c504]
  have c306 : m6.N 51 = rowOff m σ + i := by
    rw [N6 51 (by decide), N5 51 (by decide), N4 51 (by decide), N3 51 (by decide), v30]
  have s4 := H_map1 (c := 52) (bnd := 3) (K := n) (r := 9) (body := code (wstep σ))
    (fun j => bE m n + (rowOff m σ + i) * n + j) (fun j => ext (rowU A st i σ) j)
    (fun a => Reg a ∧ a ≠ 35 ∧ a ≠ 42 ∧ a ≠ 44) (by decide) (by decide)
    m6 hI6.i0 hI6.i1 hI6.i3 (fun a _ b _ h => by omega) (fun a _ => by unfold Reg; omega)
    (fun j hj m7 hcj hN hF => by
      have hB7 : Base A st m7.R := hB6.congr
        (fun a ha => hF a (by unfold Reg; omega) (fun _ _ => by omega))
      have f35 : m7.R 35 = m6.R 35 := hF 35 (by simp) (fun _ _ => by omega)
      have f42 : m7.R 42 = st.r i := by
        rw [← r6]; exact hF 42 (by simp) (fun _ _ => by omega)
      have f44 : m7.R 44 = st.r i * st.r i := by
        rw [← rr6]; exact hF 44 (by simp) (fun _ _ => by omega)
      have e1 : Ad.val ⟨10, 50, 3, 52⟩ m7.N = 102 + i * n + j := by
        unfold Ad.val
        simp [hN 10 (by decide), hN 50 (by decide), hN 3 (by decide), hI6.i10, hI6.i3, c506, hcj]
      have e2 : Ad.val ⟨13, 50, 3, 52⟩ m7.N = bT m n + i * n + j := by
        unfold Ad.val
        simp [hN 13 (by decide), hN 50 (by decide), hN 3 (by decide), hI6.i13, hI6.i3, c506, hcj]
      have e3 : Ad.val ⟨11, 0, 0, 52⟩ m7.N = bx m n + j := by
        unfold Ad.val
        simp [hN 11 (by decide), hN 0 (by decide), hI6.i11, hI6.i0, hcj]
      have e4 : Ad.val ⟨12, 0, 0, 52⟩ m7.N = bV m n + j := by
        unfold Ad.val
        simp [hN 12 (by decide), hN 0 (by decide), hI6.i12, hI6.i0, hcj]
      have e5 : Ad.val ⟨21, 51, 3, 52⟩ m7.N = bE m n + (rowOff m σ + i) * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 51 (by decide), hN 3 (by decide), hI6.i21, hI6.i3, c306, hcj]
      have cl := cell_lt' i.isLt hj
      have h10 := hB7.con.c0
      refine H_codeK (c := 52) (by cases σ <;> simp [wstep, sgnS, RI.ok, Ad.ok])
        (by rw [hN 0 (by decide), hI6.i0]) (by rw [hN 1 (by decide), hI6.i1])
        (by cases σ <;> simp [wstep, sgnS, cost, RI.cost]) (by decide) (fun m8 R8 N8 => ?_)
      refine ⟨?_, fun a ha hne => ?_, fun x hx => N8 x (by omega)⟩
      · have key : ext (rowU A st i σ) j
            = ((sgn σ * (m7.R (102 + i * n + j) * m7.R (bT m n + i * n + j))) / m7.R 42
                - (m7.R (102 + i * n + j) * m7.R (bT m n + i * n + j))
                    * (m7.R (102 + i * n + j) * m7.R (bT m n + i * n + j))
                    * m7.R (bx m n + j) / m7.R 44)
              * m7.R (bV m n + j) * m7.R 35 := by
          rw [hB7.abT i j hj, hB7.xx j hj, hB7.vv j hj, f35, f6, f42, f44]
          unfold bn xn vn ext rowU gradU p vind
          simp only [dif_pos hj]
          by_cases h1 : IsMedium A st i ∧ -1 ≤ u A st i σ
          · rw [if_pos h1, if_pos h1]
            by_cases h2 : (⟨j, hj⟩ : Fin n) ∈ st.V
            · rw [if_pos h2, if_pos h2]; ring
            · rw [if_neg h2, if_neg h2]; ring
          · rw [if_neg h1, if_neg h1]; ring
        rw [R8, key]
        exact run_wstep σ m7.N m7.R _ _ _ _ _ e1 e2 e3 e4 e5 (by omega) (by omega) (by omega)
          (by omega) (by omega) _ _ _ rfl rfl rfl h10 |>.trans (by ring)
      · rw [R8]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [wstep, List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> cases σ <;> simp only [sgnS, RI.dst, e5] <;> omega)
  refine s4.mono (fun m7 ⟨v7, F7, N7⟩ => ⟨v7, fun a ha hne => ?_, fun x hx => ?_⟩) le_rfl
  · rw [F7 a (fun h => ha h.1) hne, F6 a ha, F5 a ha, F4 a ha, F3 a ha, R2]
  · rw [N7 x (by omega), N6 x (by omega), N5 x (by omega), N4 x (by omega), N3 x (by omega),
      N2 x (by omega)]

/-! ### The gradient row and the unit rows -/

def gS : Stmt :=
  forN 50 3 (code [.load 31 ⟨16, 0, 0, 50⟩, .load 32 ⟨12, 0, 0, 50⟩, .mul 33 31 32,
    .store ⟨21, 27, 3, 50⟩ 33])

lemma gS_spec (m1 : Mem) (hI : Idx m n m1.N) (hB : Base A st m1.R) (g : Fin n → ℝ)
    (hg : ∀ j : Fin n, m1.R (bg m n + j) = g j) :
    H gS m1 (fun m2 => (∀ j < n, m2.R (bE m n + 3 * m * n + j) = ext (rowg st g) j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + 3 * m * n + j) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * 1) := by
  have bs := bases m n
  have e0 : bE m n = bg m n + n + n * n + n * n + n + n := rfl
  refine H_map1 (c := 50) (bnd := 3) (K := n) (r := 1) (body := code _)
    (fun j => bE m n + 3 * m * n + j) (fun j => ext (rowg st g) j) Reg (by decide) (by decide)
    m1 hI.i0 hI.i1 hI.i3 (fun a _ b _ h => by omega) (fun a _ => by unfold Reg; omega)
    (fun j hj m2 hc hN hF => ?_)
  have hB2 : Base A st m2.R := hB.congr
    (fun a ha => hF a (by unfold Reg; omega) (fun _ _ => by omega))
  have e1 : Ad.val ⟨16, 0, 0, 50⟩ m2.N = bg m n + j := by
    unfold Ad.val; simp [hN 16 (by decide), hN 0 (by decide), hI.i16, hI.i0, hc]
  have e2 : Ad.val ⟨12, 0, 0, 50⟩ m2.N = bV m n + j := by
    unfold Ad.val; simp [hN 12 (by decide), hN 0 (by decide), hI.i12, hI.i0, hc]
  have e3 : Ad.val ⟨21, 27, 3, 50⟩ m2.N = bE m n + 3 * m * n + j := by
    unfold Ad.val
    simp [hN 21 (by decide), hN 27 (by decide), hN 3 (by decide), hI.i21, hI.i27, hI.i3, hc]
  have gv : m2.R (bg m n + j) = g ⟨j, hj⟩ := by
    rw [hF _ (by unfold Reg; omega) (fun _ _ => by omega)]; exact hg ⟨j, hj⟩
  refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI.i0])
    (by rw [hN 1 (by decide), hI.i1]) (by simp [cost, RI.cost]) (by decide) (fun m3 R3 N3 => ?_)
  refine ⟨?_, fun a ha hne => ?_, fun x hx => N3 x (by omega)⟩
  · have key : ext (rowg st g) j = g ⟨j, hj⟩ * vn st j := by
      unfold ext rowg vn ext vind
      rw [dif_pos hj, dif_pos hj]
      split_ifs <;> simp
    rw [R3, key, ← gv, ← hB2.vv j hj]
    simp (disch := omega) [run, List.foldl, RI.sem, e1, e2, e3, Function.update_self,
      Function.update_of_ne]
  · rw [R3]
    refine run_frame _ _ _ _ (fun y hy => ?_)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    unfold Reg at ha
    rcases hy with rfl | rfl | rfl | rfl <;> simp only [RI.dst, e3] <;> omega

def unitBody : Stmt :=
  .seq (RAM.block [.nadd 51 28 50])
  (.seq (forN 52 3 (code [.store ⟨21, 51, 3, 52⟩ 10]))
    (code [.load 31 ⟨12, 0, 0, 50⟩, .sub 32 11 31, .store ⟨21, 51, 3, 50⟩ 32]))

def unitS : Stmt := forN 50 3 unitBody

lemma unitBody_spec (i : Fin n) (m1 : Mem) (hI : Idx m n m1.N) (hB : Base A st m1.R)
    (hc : m1.N 50 = i) :
    H unitBody m1 (fun m2 =>
      (∀ j < n, m2.R (bE m n + (3 * m + 1 + i) * n + j) = ext (rowE st i) j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + (3 * m + 1 + i) * n + j) → m2.R a = m1.R a) ∧
      ∀ x ≤ 50, m2.N x = m1.N x) 1 := by
  have bs := bases m n
  have s00 : H (RAM.block [.nadd 51 28 50]) m1 (fun m2 => m2.R = m1.R ∧
      m2.N 51 = 3 * m + 1 + i ∧ ∀ x, x ≠ 51 → m2.N x = m1.N x) 0 := by
    refine (H.block (Q := fun m2 => m2.R = m1.R ∧ m2.N 51 = 3 * m + 1 + i ∧
      ∀ x, x ≠ 51 → m2.N x = m1.N x) ⟨rfl, ?_, fun x hx => ?_⟩).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    · simp only [effs, List.foldl, Op.eff, Function.update_self, hI.i28, hc]
    · simp [effs, Op.eff, Function.update_of_ne hx]
  refine (H.seq (r2 := n * 0 + 1) s00 (fun m2 ⟨R2, v30, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hB2 : Base A st m2.R := R2 ▸ hB
  have c50 : m2.N 50 = i := by rw [N2 50 (by decide), hc]
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have s1 := H_map1 (c := 52) (bnd := 3) (K := n) (r := 0)
    (body := code [.store ⟨21, 51, 3, 52⟩ 10])
    (fun j => bE m n + (3 * m + 1 + i) * n + j) (fun _ => (0 : ℝ)) Reg (by decide) (by decide)
    m2 hI2.i0 hI2.i1 hI2.i3 (fun a _ b _ h => by omega) (fun a _ => by unfold Reg; omega)
    (fun j hj m3 hcj hN hF => by
      have e : Ad.val ⟨21, 51, 3, 52⟩ m3.N = bE m n + (3 * m + 1 + i) * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 51 (by decide), hN 3 (by decide), hI2.i21, hI2.i3, v30, hcj]
      have z : m3.R 10 = 0 := by
        rw [hF 10 (by unfold Reg; omega) (fun _ _ => by omega), hB2.con.c0]
      refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ⟨?_, fun a ha hne => ?_, fun x hx => N4 x (by omega)⟩)
      · rw [R4]; simp only [run, List.foldl, RI.sem, e, z, Function.update_self]
      · rw [R4]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        rw [List.mem_singleton] at hy
        subst hy; simp only [RI.dst, e]; exact hne)
  refine H.seq s1 (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have hB3 : Base A st m3.R := hB2.congr
    (fun a ha => F3 a (by unfold Reg; omega) (fun _ _ => by omega))
  have c503 : m3.N 50 = i := by rw [N3 50 (by decide), c50]
  have c303 : m3.N 51 = 3 * m + 1 + i := by rw [N3 51 (by decide), v30]
  have e1 : Ad.val ⟨12, 0, 0, 50⟩ m3.N = bV m n + i := by
    unfold Ad.val; simp [hI3.i12, hI3.i0, c503]
  have e2 : Ad.val ⟨21, 51, 3, 50⟩ m3.N = bE m n + (3 * m + 1 + i) * n + i := by
    unfold Ad.val; simp [hI3.i21, hI3.i3, c303, c503]
  have hil := i.isLt
  refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI3.i0 hI3.i1 (by simp [cost, RI.cost])
    (by decide) (fun m4 R4 N4 => ?_)
  have rest : ∀ a, ¬ Reg a → a ≠ bE m n + (3 * m + 1 + i) * n + i → m4.R a = m3.R a := by
    intro a ha hne
    rw [R4]
    refine run_frame _ _ _ _ (fun y hy => ?_)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    unfold Reg at ha
    rcases hy with rfl | rfl | rfl <;> simp only [RI.dst, e2] <;> omega
  refine ⟨fun j hj => ?_, fun a ha hne => ?_, fun x hx => ?_⟩
  · by_cases h : j = i
    · subst h
      have key : ext (rowE st i) i = 1 - vn st i := by
        simp only [vn, ext_fin, rowE, vind, if_true]
        split_ifs <;> norm_num
      rw [key, ← hB3.vv _ hil, ← hB3.con.c1, R4]
      simp (disch := omega) [run, List.foldl, RI.sem, e1, e2, Function.update_self,
        Function.update_of_ne]
    · have key : ext (rowE st i) j = 0 := by
        have : (⟨j, hj⟩ : Fin n) ≠ i := fun e => h (congrArg Fin.val e)
        simp [ext, hj, rowE, this]
      rw [key, rest _ (by unfold Reg; omega) (by omega), v3 j hj]
  · rw [rest a ha (hne i hil), F3 a ha hne, R2]
  · rw [N4 x (by omega), N3 x (by omega), N2 x (by omega)]

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! The orthogonal basis, the projector `P` and the matrix `Q`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P MatMulTimeLP Finset Matrix

variable {m n : ℕ}

open Classical
attribute [local irreducible] Ad.val

/-! ### Short code lemmas -/

def dotkl : List RI :=
  [.load 31 ⟨21, 50, 3, 52⟩, .load 32 ⟨21, 51, 3, 52⟩, .mul 33 31 32, .add 30 30 33]

def subkl : List RI :=
  [.load 31 ⟨21, 50, 3, 52⟩, .load 32 ⟨21, 51, 3, 52⟩, .mul 33 35 32, .sub 36 31 33,
    .store ⟨21, 50, 3, 52⟩ 36]

def sqk : List RI := [.load 31 ⟨21, 50, 3, 52⟩, .mul 33 31 31, .add 30 30 33]

lemma run_dotkl (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨21, 50, 3, 52⟩ N = a1)
    (e2 : Ad.val ⟨21, 51, 3, 52⟩ N = a2) (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) :
    run N dotkl R 30 = R 30 + R a1 * R a2 := by
  unfold dotkl
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_subkl (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨21, 50, 3, 52⟩ N = a1)
    (e2 : Ad.val ⟨21, 51, 3, 52⟩ N = a2) (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) :
    run N subkl R a1 = R a1 - R 35 * R a2 := by
  unfold subkl
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_sqk (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 : ℕ) (e1 : Ad.val ⟨21, 50, 3, 52⟩ N = a1)
    (h1 : 100 ≤ a1) : run N sqk R 30 = R 30 + R a1 * R a1 := by
  unfold sqk
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma frame_code (N : ℕ → ℕ) (l : List RI) (R : ℕ → ℝ) (a : ℕ) (ha : ¬ Reg a)
    (h : ∀ x ∈ l, Reg (x.dst N) ∨ a ≠ x.dst N) : run N l R a = R a := by
  refine run_frame _ _ _ _ (fun x hx => ?_)
  rcases h x hx with h | h
  · intro e; exact ha (e ▸ h)
  · exact h

lemma const30 (m1 : Mem) (h0 : m1.N 0 = 0) (h1 : m1.N 1 = 1) :
    H (code [.const 30 0]) m1 (fun m2 => m2.R 30 = 0 ∧
      (∀ a, a ≠ 30 → m2.R a = m1.R a) ∧ ∀ x < 100, m2.N x = m1.N x) 0 := by
  refine H_codeK (c := 50) (by simp [RI.ok]) h0 h1 (by simp [cost, RI.cost]) (by decide)
    (fun m2 R2 N2 => ⟨?_, fun a ha => ?_, N2⟩)
  · rw [R2]; simp [run, RI.sem]
  · rw [R2]; simp [run, RI.sem, Function.update_of_ne ha]

/-! ### Gram–Schmidt -/

def gsProj : Stmt :=
  .seq (code [.const 30 0]) (.seq (forN 52 3 (code dotkl))
    (.seq (code [.load 34 ⟨22, 0, 0, 51⟩, .div 35 30 34]) (forN 52 3 (code subkl))))

def gsNorm : Stmt :=
  .seq (code [.const 30 0]) (.seq (forN 52 3 (code sqk)) (code [.store ⟨22, 0, 0, 50⟩ 30]))

/-- The rows of `E` in memory. -/
def Emem (m n : ℕ) (R : ℕ → ℝ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ k < rows m n, ∀ j < n, R (bE m n + k * n + j) = f k j

lemma gsProj_spec (K L : ℕ) (hK : K < rows m n) (hL : L < K) (m1 : Mem) (hI : Idx m n m1.N)
    (c50 : m1.N 50 = K) (c51 : m1.N 51 = L) (w v : ℕ → ℝ)
    (hw : ∀ j < n, m1.R (bE m n + K * n + j) = w j)
    (hv : ∀ j < n, m1.R (bE m n + L * n + j) = v j)
    (hnrm : m1.R (bN m n + L) = dot n v v) :
    H gsProj m1 (fun m2 => (∀ j < n, m2.R (bE m n + K * n + j) = gstep n w v j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + K * n + j) → m2.R a = m1.R a) ∧
      ∀ x ≤ 51, m2.N x = m1.N x) (n * 2 + (1 + n * 2)) := by
  have bs := bases m n
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have hLr : L < rows m n := hL.trans hK
  have cK : ∀ j < n, bE m n + K * n + j < bN m n := fun j hj => by
    have := cell_lt' hK hj; omega
  have cL : ∀ j < n, bE m n + L * n + j < bN m n := fun j hj => by
    have := cell_lt' hLr hj; omega
  unfold gsProj
  refine (H.seq (r2 := n * 2 + (1 + n * 2)) (const30 m1 hI.i0 hI.i1)
    (fun m2 ⟨z2, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have s1 := H_sum (c := 52) (bnd := 3) (K := n) (r := 2) (body := code dotkl) 30 (by decide)
    (fun j => w j * v j) (by decide) (by decide) m2 hI2.i0 hI2.i1 hI2.i3 z2
    (fun j hj m3 hcj hN hF => by
      have e1 : Ad.val ⟨21, 50, 3, 52⟩ m3.N = bE m n + K * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 50 (by decide), hN 3 (by decide), hI2.i21, hI2.i3,
          N2 50 (by decide), c50, hcj]
      have e2 : Ad.val ⟨21, 51, 3, 52⟩ m3.N = bE m n + L * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 51 (by decide), hN 3 (by decide), hI2.i21, hI2.i3,
          N2 51 (by decide), c51, hcj]
      have a1 : m3.R (bE m n + K * n + j) = w j := by
        rw [hF _ (by unfold Reg; omega), F2 _ (by omega), hw j hj]
      have a2 : m3.R (bE m n + L * n + j) = v j := by
        rw [hF _ (by unfold Reg; omega), F2 _ (by omega), hv j hj]
      refine H_codeK (c := 52) (by simp [dotkl, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [dotkl, cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, fun x hx => N4 x (by omega)⟩)
      · rw [R4, run_dotkl _ _ _ _ e1 e2 (by omega) (by omega), a1, a2]
      · rw [R4]
        refine frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)
        simp only [dotkl, List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;> omega)
  refine H.seq s1 (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have s2 : H (code [.load 34 ⟨22, 0, 0, 51⟩, .div 35 30 34]) m3 (fun m4 =>
      m4.R 35 = dot n w v / dot n v v ∧ (∀ a, ¬ Reg a → m4.R a = m3.R a) ∧
      ∀ x < 100, m4.N x = m3.N x) 1 := by
    have e : Ad.val ⟨22, 0, 0, 51⟩ m3.N = bN m n + L := by
      unfold Ad.val
      simp [hI3.i22, hI3.i0, N3 51 (by decide), N2 51 (by decide), c51]
    have a1 : m3.R (bN m n + L) = dot n v v := by
      rw [F3 _ (by unfold Reg; omega), F2 _ (by omega), hnrm]
    have a2 : m3.R 30 = dot n w v := v3
    refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI3.i0 hI3.i1 (by simp [cost, RI.cost])
      (by decide) (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, N4⟩)
    · rw [R4]
      simp (disch := omega) [run, List.foldl, RI.sem, e, a1, a2, Function.update_self,
        Function.update_of_ne]
    · rw [R4]
      refine frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;> omega
  refine H.seq s2 (fun m4 ⟨v4, F4, N4⟩ => ?_)
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  have s3 := H_map1 (c := 52) (bnd := 3) (K := n) (r := 2) (body := code subkl)
    (fun j => bE m n + K * n + j) (fun j => gstep n w v j) (fun a => Reg a ∧ a ≠ 35)
    (by decide) (by decide) m4 hI4.i0 hI4.i1 hI4.i3 (fun a _ b _ h => by omega)
    (fun a _ => by unfold Reg; omega)
    (fun j hj m5 hcj hN hF => by
      have e1 : Ad.val ⟨21, 50, 3, 52⟩ m5.N = bE m n + K * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 50 (by decide), hN 3 (by decide), hI4.i21, hI4.i3,
          N4 50 (by decide), N3 50 (by decide), N2 50 (by decide), c50, hcj]
      have e2 : Ad.val ⟨21, 51, 3, 52⟩ m5.N = bE m n + L * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 51 (by decide), hN 3 (by decide), hI4.i21, hI4.i3,
          N4 51 (by decide), N3 51 (by decide), N2 51 (by decide), c51, hcj]
      have a1 : m5.R (bE m n + K * n + j) = w j := by
        rw [hF _ (by unfold Reg; omega) (fun i hi => by omega), F4 _ (by unfold Reg; omega),
          F3 _ (by unfold Reg; omega), F2 _ (by omega), hw j hj]
      have a2 : m5.R (bE m n + L * n + j) = v j := by
        have h1 := cell_lt' hL hj
        rw [hF _ (by unfold Reg; omega) (fun i hi => by omega), F4 _ (by unfold Reg; omega),
          F3 _ (by unfold Reg; omega), F2 _ (by omega), hv j hj]
      have a3 : m5.R 35 = dot n w v / dot n v v := by
        rw [hF 35 (by simp) (fun i _ => by omega), v4]
      refine H_codeK (c := 52) (by simp [subkl, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI4.i0])
        (by rw [hN 1 (by decide), hI4.i1]) (by simp [subkl, cost, RI.cost]) (by decide)
        (fun m6 R6 N6 => ⟨?_, fun a ha hne => ?_, fun x hx => N6 x (by omega)⟩)
      · rw [R6, run_subkl _ _ _ _ e1 e2 (by omega) (by omega), a1, a2, a3]
        rfl
      · rw [R6]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [subkl, List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e1] <;> omega)
  refine s3.mono (fun m5 ⟨v5, F5, N5⟩ => ⟨v5, fun a ha hne => ?_, fun x hx => ?_⟩) le_rfl
  · rw [F5 a (fun h => ha h.1) hne, F4 a ha, F3 a ha, F2 a (by unfold Reg at ha; omega)]
  · rw [N5 x (by omega), N4 x (by omega), N3 x (by omega), N2 x (by omega)]

lemma gsNorm_spec (K : ℕ) (hK : K < rows m n) (m1 : Mem) (hI : Idx m n m1.N)
    (c50 : m1.N 50 = K) (w : ℕ → ℝ) (hw : ∀ j < n, m1.R (bE m n + K * n + j) = w j) :
    H gsNorm m1 (fun m2 => m2.R (bN m n + K) = dot n w w ∧
      (∀ a, ¬ Reg a → a ≠ bN m n + K → m2.R a = m1.R a) ∧ ∀ x ≤ 51, m2.N x = m1.N x)
      (n * 2) := by
  have bs := bases m n
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have cK : ∀ j < n, bE m n + K * n + j < bN m n := fun j hj => by
    have := cell_lt' hK hj; omega
  unfold gsNorm
  refine (H.seq (r2 := n * 2 + 0) (const30 m1 hI.i0 hI.i1)
    (fun m2 ⟨z2, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have s1 := H_sum (c := 52) (bnd := 3) (K := n) (r := 2) (body := code sqk) 30 (by decide)
    (fun j => w j * w j) (by decide) (by decide) m2 hI2.i0 hI2.i1 hI2.i3 z2
    (fun j hj m3 hcj hN hF => by
      have e1 : Ad.val ⟨21, 50, 3, 52⟩ m3.N = bE m n + K * n + j := by
        unfold Ad.val
        simp [hN 21 (by decide), hN 50 (by decide), hN 3 (by decide), hI2.i21, hI2.i3,
          N2 50 (by decide), c50, hcj]
      have a1 : m3.R (bE m n + K * n + j) = w j := by
        rw [hF _ (by unfold Reg; omega), F2 _ (by omega), hw j hj]
      refine H_codeK (c := 52) (by simp [sqk, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [sqk, cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, fun x hx => N4 x (by omega)⟩)
      · rw [R4, run_sqk _ _ _ e1 (by omega), a1]
      · rw [R4]
        refine frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)
        simp only [sqk, List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;> omega)
  refine H.seq s1 (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have e : Ad.val ⟨22, 0, 0, 50⟩ m3.N = bN m n + K := by
    unfold Ad.val
    simp [hI3.i22, hI3.i0, N3 50 (by decide), N2 50 (by decide), c50]
  refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI3.i0 hI3.i1 (by simp [cost, RI.cost])
    (by decide) (fun m4 R4 N4 => ⟨?_, fun a ha hne => ?_, fun x hx => ?_⟩)
  · rw [R4]
    simp only [run, List.foldl, RI.sem, e, Function.update_self]
    exact v3
  · rw [R4]
    simp only [run, List.foldl, RI.sem, e, Function.update_of_ne hne]
    rw [F3 a ha, F2 a (by unfold Reg at ha; omega)]
  · rw [N4 x (by omega), N3 x (by omega), N2 x (by omega)]

/-! ### Matrix loops -/

def matS (bnd : ℕ) (term fin : List RI) : Stmt :=
  forN 50 3 (forN 51 3 (.seq (code [.const 30 0]) (.seq (forN 52 bnd (code term)) (code fin))))

/-- `for j, l < n: T[j, l] := val j l`, where `val` is computed from an accumulated sum. -/
lemma matS_spec (bnd K base rt rf : ℕ) (term fin : List RI) (f : ℕ → ℕ → ℕ → ℝ)
    (val : ℕ → ℕ → ℝ) (hb : bnd < 30) (m1 : Mem) (hI : Idx m n m1.N) (hK : m1.N bnd = K)
    (hbase : 100 ≤ base)
    (tok : ∀ x ∈ term, x.ok) (fok : ∀ x ∈ fin, x.ok) (tc : cost term ≤ rt) (fc : cost fin ≤ rf)
    (hterm : ∀ j < n, ∀ l < n, ∀ k < K, ∀ m3 : Mem, Idx m n m3.N → m3.N 50 = j → m3.N 51 = l →
      m3.N 52 = k → (∀ a, ¬ Reg a → ¬ (base ≤ a ∧ a < base + n * n) → m3.R a = m1.R a) →
      run m3.N term m3.R 30 = m3.R 30 + f j l k ∧
        (∀ a, ¬ Reg a → run m3.N term m3.R a = m3.R a))
    (hfin : ∀ j < n, ∀ l < n, ∀ m3 : Mem, Idx m n m3.N → m3.N 50 = j → m3.N 51 = l →
      (∀ a, ¬ Reg a → ¬ (base ≤ a ∧ a < base + n * n) → m3.R a = m1.R a) →
      m3.R 30 = ∑ k ∈ range K, f j l k →
      run m3.N fin m3.R (base + j * n + l) = val j l ∧
        (∀ a, ¬ Reg a → a ≠ base + j * n + l → run m3.N fin m3.R a = m3.R a)) :
    H (matS bnd term fin) m1 (fun m2 => (∀ j < n, ∀ l < n, m2.R (base + j * n + l) = val j l) ∧
      (∀ a, ¬ Reg a → ¬ (base ≤ a ∧ a < base + n * n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * (n * (K * rt + rf))) := by
  have main := H_map2 (ci := 50) (cj := 51) (bi := 3) (bj := 3) (K := n) (L := n)
    (r := K * rt + rf)
    (body := .seq (code [.const 30 0]) (.seq (forN 52 bnd (code term)) (code fin)))
    (fun j l => base + j * n + l) val Reg (by decide) (by decide) (by decide) (by decide)
    m1 hI.i0 hI.i1 hI.i3 hI.i3
    (fun i _ j hj i' _ j' hj' h => cell_inj' hj hj' (by omega))
    (fun i _ j _ => by unfold Reg; omega)
    (fun j hj l hl m2 hc1 hc2 hN hF => by
      have hI2 : Idx m n m2.N := hI.congr (fun x hx => hN x (by omega))
      have F2 : ∀ a, ¬ Reg a → ¬ (base ≤ a ∧ a < base + n * n) → m2.R a = m1.R a := by
        intro a ha hne
        refine hF a ha (fun i' hi' j' hj' _ e => ?_)
        have := cell_lt' hi' hj'
        omega
      refine (H.seq (r2 := K * rt + rf) (const30 m2 hI2.i0 hI2.i1)
        (fun m3 ⟨z3, F3, N3⟩ => ?_)).mono (fun _ h => h) (by omega)
      have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
      have s1 := H_sum (c := 52) (bnd := bnd) (K := K) (r := rt) (body := code term) 30
        (by decide) (fun k => f j l k) (by decide) (by omega) m3 hI3.i0 hI3.i1
        (by rw [N3 bnd (by omega), hN bnd (by omega), hK]) z3
        (fun k hk m4 hck hN4 hF4 => by
          have hI4 : Idx m n m4.N := hI3.congr (fun x hx => hN4 x (by omega))
          obtain ⟨t1, t2⟩ := hterm j hj l hl k hk m4 hI4
            (by rw [hN4 50 (by decide), N3 50 (by decide), hc1])
            (by rw [hN4 51 (by decide), N3 51 (by decide), hc2]) hck
            (fun a ha hne => by
              rw [hF4 a ha, F3 a (by unfold Reg at ha; omega), F2 a ha hne])
          exact H_codeK (c := 52) tok hI4.i0 hI4.i1 tc (by decide)
            (fun m5 R5 N5 => ⟨by rw [R5]; exact t1, fun a ha => by rw [R5]; exact t2 a ha,
              fun x hx => N5 x (by omega)⟩))
      refine H.seq s1 (fun m4 ⟨v4, F4, N4⟩ => ?_)
      have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
      obtain ⟨t1, t2⟩ := hfin j hj l hl m4 hI4
        (by rw [N4 50 (by decide), N3 50 (by decide), hc1])
        (by rw [N4 51 (by decide), N3 51 (by decide), hc2])
        (fun a ha hne => by rw [F4 a ha, F3 a (by unfold Reg at ha; omega), F2 a ha hne]) v4
      refine H_codeK (c := 52) fok hI4.i0 hI4.i1 fc (by decide)
        (fun m5 R5 N5 => ⟨by rw [R5]; exact t1, fun a ha hne => ?_, fun x hx => ?_⟩)
      · rw [R5, t2 a ha hne, F4 a ha, F3 a (by unfold Reg at ha; omega)]
      · rw [N5 x (by omega), N4 x (by omega), N3 x (by omega)])
  refine main.mono (fun m2 ⟨v, F, N⟩ => ⟨v, fun a ha hne => F a ha (fun i hi j hj e => ?_), N⟩)
    le_rfl
  have := cell_lt' hi hj
  omega

/-- Add `1` to the diagonal of the `n × n` array whose base is in the index cell `b`. -/
def diagS (b : ℕ) : Stmt :=
  forN 50 3 (code [.load 31 ⟨b, 50, 3, 50⟩, .add 31 31 11, .store ⟨b, 50, 3, 50⟩ 31])

lemma diagS_spec (b base : ℕ) (hb : b < 30) (hbase : 100 ≤ base) (m1 : Mem) (hI : Idx m n m1.N)
    (hB : m1.N b = base) (h11 : m1.R 11 = 1) (M : ℕ → ℕ → ℝ)
    (hM : ∀ j < n, ∀ l < n, m1.R (base + j * n + l) = M j l) :
    H (diagS b) m1 (fun m2 =>
      (∀ j < n, ∀ l < n, m2.R (base + j * n + l) = M j l + if j = l then 1 else 0) ∧
      (∀ a, ¬ Reg a → ¬ (base ≤ a ∧ a < base + n * n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * 1) := by
  have main := H_map1 (c := 50) (bnd := 3) (K := n) (r := 1)
    (body := code [.load 31 ⟨b, 50, 3, 50⟩, .add 31 31 11, .store ⟨b, 50, 3, 50⟩ 31])
    (fun j => base + j * n + j) (fun j => M j j + 1) Reg (by decide) (by decide)
    m1 hI.i0 hI.i1 hI.i3 (fun i hi j hj h => (cell_inj' hi hj (by omega)).1)
    (fun i _ => by unfold Reg; omega)
    (fun j hj m2 hc hN hF => by
      have e : Ad.val ⟨b, 50, 3, 50⟩ m2.N = base + j * n + j := by
        unfold Ad.val
        simp [hN b (by omega), hN 3 (by decide), hB, hI.i3, hc]
      have cl := cell_lt' hj hj
      have a1 : m2.R (base + j * n + j) = M j j := by
        rw [hF _ (by unfold Reg; omega) (fun i hi h => ?_), hM j hj j hj]
        have := (cell_inj' hj (hi.trans hj) (show j * n + j = i * n + i by omega)).1
        omega
      have a2 : m2.R 11 = 1 := by
        rw [hF 11 (by unfold Reg; omega) (fun _ _ => by omega), h11]
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]; omega) (by rw [hN 0 (by decide), hI.i0])
        (by rw [hN 1 (by decide), hI.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m3 R3 N3 => ⟨?_, fun a ha hne => ?_, fun x hx => N3 x (by omega)⟩)
      · rw [R3]
        simp (disch := omega) [run, List.foldl, RI.sem, e, a1, a2, Function.update_self,
          Function.update_of_ne]
      · rw [R3]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        unfold Reg at ha
        rcases hy with rfl | rfl | rfl <;> simp only [RI.dst, e] <;> omega)
  refine main.mono (fun m2 ⟨v, F, N⟩ => ⟨fun j hj l hl => ?_, fun a ha hne => ?_, N⟩) le_rfl
  · by_cases h : j = l
    · subst h; rw [if_pos rfl]; exact v j hj
    · have cl := cell_lt' hj hl
      rw [if_neg h, add_zero, F _ (by unfold Reg; omega) (fun i hi e => ?_), hM j hj l hl]
      have := cell_inj' hl hi (show j * n + l = i * n + i by omega)
      omega
  · refine F a ha (fun i hi e => ?_)
    have := cell_lt' hi hi
    omega

/-! ### `P` and `Q` -/

def pterm : List RI :=
  [.load 31 ⟨21, 52, 3, 50⟩, .load 32 ⟨21, 52, 3, 51⟩, .mul 33 31 32, .load 34 ⟨22, 0, 0, 52⟩,
    .div 35 33 34, .add 30 30 35]

def pfin : List RI := [.sub 36 10 30, .store ⟨24, 50, 3, 51⟩ 36]

def mterm : List RI :=
  [.load 31 ⟨17, 50, 3, 52⟩, .load 32 ⟨12, 0, 0, 50⟩, .mul 33 31 32, .load 34 ⟨12, 0, 0, 52⟩,
    .mul 35 33 34, .load 36 ⟨24, 52, 3, 51⟩, .mul 37 35 36, .add 30 30 37]

def mfin : List RI :=
  [.load 34 ⟨24, 50, 3, 51⟩, .mul 35 16 34, .add 36 30 35, .store ⟨25, 50, 3, 51⟩ 36]

def qterm : List RI :=
  [.load 31 ⟨24, 50, 3, 52⟩, .load 32 ⟨25, 52, 3, 51⟩, .mul 33 31 32, .add 30 30 33]

def qfin : List RI :=
  [.load 34 ⟨24, 50, 3, 51⟩, .sub 35 30 34, .store ⟨18, 50, 3, 51⟩ 35]

lemma run_pterm (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 : ℕ) (e1 : Ad.val ⟨21, 52, 3, 50⟩ N = a1)
    (e2 : Ad.val ⟨21, 52, 3, 51⟩ N = a2) (e3 : Ad.val ⟨22, 0, 0, 52⟩ N = a3)
    (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) (h3 : 100 ≤ a3) :
    run N pterm R 30 = R 30 + R a1 * R a2 / R a3 := by
  unfold pterm
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, e3, Function.update_self,
      Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_pfin (N : ℕ → ℕ) (R : ℕ → ℝ) (a : ℕ) (e : Ad.val ⟨24, 50, 3, 51⟩ N = a)
    (h : 100 ≤ a) : run N pfin R a = R 10 - R 30 := by
  unfold pfin
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_mterm (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 a4 : ℕ)
    (e1 : Ad.val ⟨17, 50, 3, 52⟩ N = a1) (e2 : Ad.val ⟨12, 0, 0, 50⟩ N = a2)
    (e3 : Ad.val ⟨12, 0, 0, 52⟩ N = a3) (e4 : Ad.val ⟨24, 52, 3, 51⟩ N = a4)
    (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) (h3 : 100 ≤ a3) (h4 : 100 ≤ a4) :
    run N mterm R 30 = R 30 + R a1 * R a2 * R a3 * R a4 := by
  unfold mterm
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, e3, e4, Function.update_self,
      Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_mfin (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨24, 50, 3, 51⟩ N = a1)
    (e2 : Ad.val ⟨25, 50, 3, 51⟩ N = a2) (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) :
    run N mfin R a2 = R 30 + R 16 * R a1 := by
  unfold mfin
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_qterm (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨24, 50, 3, 52⟩ N = a1)
    (e2 : Ad.val ⟨25, 52, 3, 51⟩ N = a2) (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) :
    run N qterm R 30 = R 30 + R a1 * R a2 := by
  unfold qterm
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_qfin (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨24, 50, 3, 51⟩ N = a1)
    (e2 : Ad.val ⟨18, 50, 3, 51⟩ N = a2) (h1 : 100 ≤ a1) (h2 : 100 ≤ a2) :
    run N qfin R a2 = R 30 - R a1 := by
  unfold qfin
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! The assembled programs `g1` and `g2`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P MatMulTimeLP Finset Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n}

open Classical
attribute [local irreducible] Ad.val

def zeroIf : Stmt := .ite (.nlt 2 1) zeroS .skip

def pqS : Stmt :=
  .seq (matS 23 pterm pfin) (.seq (diagS 24)
    (.seq (matS 3 mterm mfin) (.seq (matS 3 qterm qfin) (diagS 18))))

def rowsS : Stmt := .seq largeS (.seq (medS true) (.seq (medS false) (.seq gS unitS)))

def rowsCost (m n : ℕ) : ℕ :=
  m * (n * 3 + (1 + n * 2)) + (m * (n * 9 + (8 + (3 + n * 9)))
    + (m * (n * 9 + (8 + (3 + n * 9))) + (n * 1 + n * 1)))

def pqCost (m n : ℕ) : ℕ :=
  n * (n * (rows m n * 3 + 1)) + (n * 1 + (n * (n * (n * 4 + 2)) + (n * (n * (n * 2 + 1)) + n * 1)))

lemma rowsS_spec (m1 : Mem) (hI : Idx m n m1.N) (hB : Base A st m1.R) (g : Fin n → ℝ)
    (hg : ∀ j : Fin n, m1.R (bg m n + j) = g j) :
    H rowsS m1 (fun m2 => Emem m n m2.R (erow A st g) ∧
      (∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (rowsCost m n) := by
  have bs := bases m n
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have hrows : rows m n = 3 * m + 1 + n := rfl
  have cE : ∀ k < rows m n, ∀ j < n, bE m n + k * n + j < bN m n := fun k hk j hj => by
    have := cell_lt' hk hj; omega
  have base_of : ∀ (m3 m2 : Mem), Base A st m2.R →
      (∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m3.R a = m2.R a) → Base A st m3.R :=
    fun m3 m2 h f => h.congr (fun a ha => f a (by unfold Reg; omega) (by omega))
  unfold rowsS rowsCost
  -- large rows
  have L := H_mapRow (c := 50) (bnd := 2) (K := m) (L := n) (r := n * 3 + (1 + n * 2))
    (body := largeBody) (fun i j => bE m n + i * n + j)
    (fun i j => erow A st g i j) (by decide) (by decide) m1 hI.i0 hI.i1 hI.i2
    (fun i _ j hj i' _ j' hj' h => (cell_inj' hj hj' (by omega)).1)
    (fun i _ j _ => by unfold Reg; omega)
    (fun i hi m2 hc hN hF => by
      have hI2 : Idx m n m2.N := hI.congr (fun x hx => hN x (by omega))
      have hB2 : Base A st m2.R := hB.congr (fun a ha => hF a (by unfold Reg; omega)
        (fun i' _ j _ => by omega))
      refine (largeBody_spec ⟨i, hi⟩ m2 hI2 hB2 hc).mono (fun m3 ⟨v, F, N⟩ => ⟨?_, F, N⟩) le_rfl
      intro j hj
      rw [v j hj, ← erow_L A st g ⟨i, hi⟩])
  refine H.seq (Q := _) (L.mono (fun m2 h => h) le_rfl) (fun m2 ⟨v2, F2, N2⟩ => ?_)
  have F2' : ∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m2.R a = m1.R a := fun a ha hne =>
    F2 a ha (fun i hi j hj e => by
      have := cE i (by omega) j hj
      omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have hB2 : Base A st m2.R := base_of _ _ hB F2'
  -- medium rows
  have med : ∀ (σ : Bool) (m2 : Mem), Idx m n m2.N → Base A st m2.R →
      H (medS σ) m2 (fun m3 =>
        (∀ i < m, ∀ j < n, m3.R (bE m n + (rowOff m σ + i) * n + j)
          = erow A st g (rowOff m σ + i) j) ∧
        (∀ a, ¬ Reg a → (∀ i < m, ∀ j < n, a ≠ bE m n + (rowOff m σ + i) * n + j) →
          m3.R a = m2.R a) ∧ ∀ x < 50, m3.N x = m2.N x)
        (m * (n * 9 + (8 + (3 + n * 9)))) := by
    intro σ m2 hI2 hB2
    exact H_mapRow (c := 50) (bnd := 2) (K := m) (L := n) (r := n * 9 + (8 + (3 + n * 9)))
      (body := medBody σ) (fun i j => bE m n + (rowOff m σ + i) * n + j)
      (fun i j => erow A st g (rowOff m σ + i) j) (by decide) (by decide) m2 hI2.i0 hI2.i1 hI2.i2
      (fun i _ j hj i' _ j' hj' h => by
        have := (cell_inj' hj hj'
          (show (rowOff m σ + i) * n + j = (rowOff m σ + i') * n + j' by omega)).1
        omega)
      (fun i _ j _ => by unfold Reg; omega)
      (fun i hi m3 hc hN hF => by
        have hI3 : Idx m n m3.N := hI2.congr (fun x hx => hN x (by omega))
        have hB3 : Base A st m3.R := hB2.congr (fun a ha => hF a (by unfold Reg; omega)
          (fun i' _ j _ => by omega))
        refine (medBody_spec σ ⟨i, hi⟩ m3 hI3 hB3 hc).mono (fun m4 ⟨v, F, N⟩ => ⟨?_, F, N⟩) le_rfl
        intro j hj
        rw [v j hj]
        cases σ
        · rw [show rowOff m false = m + m from rfl, erow_f A st g ⟨i, hi⟩]
        · rw [show rowOff m true = m from rfl, erow_t A st g ⟨i, hi⟩])
  have offlt : ∀ σ : Bool, ∀ i < m, rowOff m σ + i < 3 * m := by
    intro σ i hi
    cases σ <;> simp only [rowOff] <;> omega
  have medF : ∀ (σ : Bool) (m3 m2 : Mem), (∀ a, ¬ Reg a →
      (∀ i < m, ∀ j < n, a ≠ bE m n + (rowOff m σ + i) * n + j) → m3.R a = m2.R a) →
      ∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m3.R a = m2.R a := by
    intro σ m3 m2 F a ha hne
    refine F a ha (fun i hi j hj e => ?_)
    have := offlt σ i hi
    have := cE (rowOff m σ + i) (by omega) j hj
    omega
  refine H.seq (med true m2 hI2 hB2) (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have hB3 : Base A st m3.R := base_of _ _ hB2 (medF true _ _ F3)
  refine H.seq (med false m3 hI3 hB3) (fun m4 ⟨v4, F4, N4⟩ => ?_)
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  have hB4 : Base A st m4.R := base_of _ _ hB3 (medF false _ _ F4)
  have F4' : ∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m4.R a = m1.R a := fun a ha hne => by
    rw [medF false _ _ F4 a ha hne, medF true _ _ F3 a ha hne, F2' a ha hne]
  have hg4 : ∀ j : Fin n, m4.R (bg m n + j) = g j := fun j => by
    have := j.isLt
    have bsH : bH m n = bg m n + n := rfl
    rw [F4' _ (by unfold Reg; omega) (by omega)]
    exact hg j
  refine H.seq (gS_spec m4 hI4 hB4 g hg4) (fun m5 ⟨v5, F5, N5⟩ => ?_)
  have e3 : bE m n + 3 * m * n = bE m n + (3 * m) * n := rfl
  have F5' : ∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bN m n) → m5.R a = m4.R a := fun a ha hne =>
    F5 a ha (fun j hj e => by
      have := cE (3 * m) (by omega) j hj
      omega)
  have hI5 : Idx m n m5.N := hI4.congr (fun x hx => N5 x (by omega))
  have hB5 : Base A st m5.R := base_of _ _ hB4 F5'
  have U := H_mapRow (c := 50) (bnd := 3) (K := n) (L := n) (r := 1) (body := unitBody)
    (fun i j => bE m n + (3 * m + 1 + i) * n + j) (fun i j => erow A st g (3 * m + 1 + i) j)
    (by decide) (by decide) m5 hI5.i0 hI5.i1 hI5.i3
    (fun i _ j hj i' _ j' hj' h => by
      have := (cell_inj' hj hj'
        (show (3 * m + 1 + i) * n + j = (3 * m + 1 + i') * n + j' by omega)).1
      omega)
    (fun i _ j _ => by unfold Reg; omega)
    (fun i hi m6 hc hN hF => by
      have hI6 : Idx m n m6.N := hI5.congr (fun x hx => hN x (by omega))
      have hB6 : Base A st m6.R := hB5.congr (fun a ha => hF a (by unfold Reg; omega)
        (fun i' _ j _ => by omega))
      refine (unitBody_spec ⟨i, hi⟩ m6 hI6 hB6 hc).mono (fun m7 ⟨v, F, N⟩ => ⟨?_, F, N⟩) le_rfl
      intro j hj
      rw [v j hj, ← erow_E A st g ⟨i, hi⟩])
  refine U.mono (fun m6 ⟨v6, F6, N6⟩ => ⟨?_, fun a ha hne => ?_, fun x hx => ?_⟩) le_rfl
  · intro k hk j hj
    have ck := cE k hk j hj
    -- which block is `k` in
    have nU : k < 3 * m + 1 → m6.R (bE m n + k * n + j) = m5.R (bE m n + k * n + j) := by
      intro h
      refine F6 _ (by unfold Reg; omega) (fun i hi j' hj' e => ?_)
      have := (cell_inj' hj hj' (show k * n + j = (3 * m + 1 + i) * n + j' by omega)).1
      omega
    have ng : k < 3 * m → m5.R (bE m n + k * n + j) = m4.R (bE m n + k * n + j) := by
      intro h
      refine F5 _ (by unfold Reg; omega) (fun j' hj' e => ?_)
      have := (cell_inj' hj hj' (show k * n + j = (3 * m) * n + j' by omega)).1
      omega
    have nm : ∀ (σ : Bool) (m3 m2 : Mem), (∀ a, ¬ Reg a →
        (∀ i < m, ∀ j < n, a ≠ bE m n + (rowOff m σ + i) * n + j) → m3.R a = m2.R a) →
        (k < rowOff m σ ∨ rowOff m σ + m ≤ k) →
        m3.R (bE m n + k * n + j) = m2.R (bE m n + k * n + j) := by
      intro σ m3 m2 F h
      refine F _ (by unfold Reg; omega) (fun i hi j' hj' e => ?_)
      have := (cell_inj' hj hj' (show k * n + j = (rowOff m σ + i) * n + j' by omega)).1
      omega
    have ot : rowOff m true = m := rfl
    have of' : rowOff m false = m + m := rfl
    by_cases c1 : k < m
    · rw [nU (by omega), ng (by omega), nm false _ _ F4 (Or.inl (by omega)),
        nm true _ _ F3 (Or.inl (by omega))]
      exact v2 k c1 j hj
    by_cases c2 : k < m + m
    · rw [nU (by omega), ng (by omega), nm false _ _ F4 (Or.inl (by omega))]
      have := v3 (k - m) (by omega) j hj
      rwa [ot, show m + (k - m) = k by omega] at this
    by_cases c3 : k < 3 * m
    · rw [nU (by omega), ng c3]
      have := v4 (k - (m + m)) (by omega) j hj
      rwa [of', show m + m + (k - (m + m)) = k by omega] at this
    by_cases c4 : k = 3 * m
    · subst c4
      rw [nU (by omega), erow_g]
      exact v5 j hj
    · have := v6 (k - (3 * m + 1)) (by omega) j hj
      rwa [show 3 * m + 1 + (k - (3 * m + 1)) = k by omega] at this
  · rw [F6 a ha (fun i hi j hj e => by
      have := cE (3 * m + 1 + i) (by omega) j hj
      omega), F5' a ha hne, F4' a ha hne]
  · rw [N6 x hx, N5 x hx, N4 x hx, N3 x hx, N2 x hx]

lemma pqS_spec (m1 : Mem) (hI : Idx m n m1.N) (hC : Const n m1.R)
    (hV : ∀ j : Fin n, m1.R (bV m n + j) = vind st j) (g : Fin n → ℝ)
    (Hm : Matrix (Fin n) (Fin n) ℝ) (hH : ∀ j k : Fin n, m1.R (bH m n + j * n + k) = Hm j k)
    (hE : Emem m n m1.R (gsOut n (erow A st g) (rows m n)))
    (hN : ∀ k < rows m n, m1.R (bN m n + k)
      = dot n (basis n (erow A st g) k) (basis n (erow A st g) k)) :
    H pqS m1 (fun m2 => (∀ j l : Fin n, m2.R (bP m n + j * n + l) = Pmat A st g j l) ∧
      (∀ j l : Fin n, m2.R (bQ m n + j * n + l) = Qm A st g Hm j l) ∧
      (∀ a, ¬ Reg a → ¬ (bP m n ≤ a ∧ a < bM m n + n * n) → ¬ (bQ m n ≤ a ∧ a < bQ m n + n * n) →
        m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (pqCost m n) := by
  have bs := bases m n
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have bsP : bP m n = bN m n + rows m n := rfl
  have bsM : bM m n = bP m n + n * n := rfl
  have bsQ : bz m n = bQ m n + n * n := rfl
  have bsH : bQ m n = bH m n + n * n := rfl
  have bsV : bT m n = bV m n + n := rfl
  have cE : ∀ k < rows m n, ∀ j < n, bE m n + k * n + j < bN m n := fun k hk j hj => by
    have := cell_lt' hk hj; omega
  set e := erow A st g with he
  have hrows : rows m n = 3 * m + 1 + n := rfl
  unfold pqS pqCost
  -- P
  have s1 := matS_spec (m := m) (n := n) 23 (rows m n) (bP m n) 3 1 pterm pfin
    (fun j l k => basis n e k j * basis n e k l / dot n (basis n e k) (basis n e k))
    (fun j l => 0 - ∑ k ∈ range (rows m n),
      basis n e k j * basis n e k l / dot n (basis n e k) (basis n e k))
    (by decide) m1 hI hI.i23 (by omega) (by simp [pterm, RI.ok, Ad.ok])
    (by simp [pfin, RI.ok, Ad.ok]) (by simp [pterm, cost, RI.cost])
    (by simp [pfin, cost, RI.cost])
    (fun j hj l hl k hk m3 hI3 c50 c51 c52 hF => by
      have e1 : Ad.val ⟨21, 52, 3, 50⟩ m3.N = bE m n + k * n + j := by
        unfold Ad.val; simp [hI3.i21, hI3.i3, c50, c52]
      have e2 : Ad.val ⟨21, 52, 3, 51⟩ m3.N = bE m n + k * n + l := by
        unfold Ad.val; simp [hI3.i21, hI3.i3, c51, c52]
      have e3 : Ad.val ⟨22, 0, 0, 52⟩ m3.N = bN m n + k := by
        unfold Ad.val; simp [hI3.i22, hI3.i0, c52]
      have c1 := cE k hk j hj
      have c2 := cE k hk l hl
      have v1 : m3.R (bE m n + k * n + j) = basis n e k j := by
        rw [hF _ (by unfold Reg; omega) (by omega), hE k hk j hj, gsOut_lt n e _ k hk]
      have v2 : m3.R (bE m n + k * n + l) = basis n e k l := by
        rw [hF _ (by unfold Reg; omega) (by omega), hE k hk l hl, gsOut_lt n e _ k hk]
      have v3 : m3.R (bN m n + k) = dot n (basis n e k) (basis n e k) := by
        rw [hF _ (by unfold Reg; omega) (by omega), hN k hk]
      refine ⟨by rw [run_pterm _ _ _ _ _ e1 e2 e3 (by omega) (by omega) (by omega), v1, v2, v3],
        fun a ha => frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)⟩
      simp only [pterm, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;>
        omega)
    (fun j hj l hl m3 hI3 c50 c51 hF h30 => by
      have e1 : Ad.val ⟨24, 50, 3, 51⟩ m3.N = bP m n + j * n + l := by
        unfold Ad.val; simp [hI3.i24, hI3.i3, c50, c51]
      have z : m3.R 10 = 0 := by
        rw [hF 10 (by unfold Reg; omega) (by omega), hC.c0]
      refine ⟨by rw [run_pfin _ _ _ e1 (by omega), z, h30], fun a ha hne => frame_code _ _ _ _ ha
        (fun y hy => ?_)⟩
      simp only [pfin, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inr (by simp only [RI.dst, e1]; exact hne))
  refine H.seq s1 (fun m2 ⟨v2, F2, N2⟩ => ?_)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have s2 := diagS_spec (m := m) (n := n) 24 (bP m n) (by decide) (by omega) m2 hI2 hI2.i24
    (by rw [F2 11 (by unfold Reg; omega) (by omega), hC.c1]) _ v2
  refine H.seq s2 (fun m3 ⟨v3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  have F3' : ∀ a, ¬ Reg a → ¬ (bP m n ≤ a ∧ a < bP m n + n * n) → m3.R a = m1.R a :=
    fun a ha hne => by rw [F3 a ha hne, F2 a ha hne]
  have P3 : ∀ j < n, ∀ l < n, m3.R (bP m n + j * n + l) = Pm n e (rows m n) j l := by
    intro j hj l hl
    rw [v3 j hj l hl]
    unfold Pm
    split_ifs <;> ring
  -- M1
  have s3 := matS_spec (m := m) (n := n) 3 n (bM m n) 4 2 mterm mfin
    (fun j l k => m1.R (bH m n + j * n + k) * m1.R (bV m n + j) * m1.R (bV m n + k)
      * Pm n e (rows m n) k l)
    (fun j l => (∑ k ∈ range n, m1.R (bH m n + j * n + k) * m1.R (bV m n + j)
      * m1.R (bV m n + k) * Pm n e (rows m n) k l) + eta n * Pm n e (rows m n) j l)
    (by decide) m3 hI3 hI3.i3 (by omega) (by simp [mterm, RI.ok, Ad.ok])
    (by simp [mfin, RI.ok, Ad.ok]) (by simp [mterm, cost, RI.cost])
    (by simp [mfin, cost, RI.cost])
    (fun j hj l hl k hk m4 hI4 c50 c51 c52 hF => by
      have e1 : Ad.val ⟨17, 50, 3, 52⟩ m4.N = bH m n + j * n + k := by
        unfold Ad.val; simp [hI4.i17, hI4.i3, c50, c52]
      have e2 : Ad.val ⟨12, 0, 0, 50⟩ m4.N = bV m n + j := by
        unfold Ad.val; simp [hI4.i12, hI4.i0, c50]
      have e3 : Ad.val ⟨12, 0, 0, 52⟩ m4.N = bV m n + k := by
        unfold Ad.val; simp [hI4.i12, hI4.i0, c52]
      have e4 : Ad.val ⟨24, 52, 3, 51⟩ m4.N = bP m n + k * n + l := by
        unfold Ad.val; simp [hI4.i24, hI4.i3, c52, c51]
      have c1 := cell_lt' hj hk
      have c2 := cell_lt' hk hl
      have v1 : m4.R (bH m n + j * n + k) = m1.R (bH m n + j * n + k) := by
        rw [hF _ (by unfold Reg; omega) (by omega), F3' _ (by unfold Reg; omega) (by omega)]
      have v2' : m4.R (bV m n + j) = m1.R (bV m n + j) := by
        rw [hF _ (by unfold Reg; omega) (by omega), F3' _ (by unfold Reg; omega) (by omega)]
      have v3' : m4.R (bV m n + k) = m1.R (bV m n + k) := by
        rw [hF _ (by unfold Reg; omega) (by omega), F3' _ (by unfold Reg; omega) (by omega)]
      have v4' : m4.R (bP m n + k * n + l) = Pm n e (rows m n) k l := by
        rw [hF _ (by unfold Reg; omega) (by omega), P3 k hk l hl]
      refine ⟨by rw [run_mterm _ _ _ _ _ _ e1 e2 e3 e4 (by omega) (by omega) (by omega)
          (by omega), v1, v2', v3', v4'],
        fun a ha => frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)⟩
      simp only [mterm, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;>
        unfold Reg <;> omega)
    (fun j hj l hl m4 hI4 c50 c51 hF h30 => by
      have e1 : Ad.val ⟨24, 50, 3, 51⟩ m4.N = bP m n + j * n + l := by
        unfold Ad.val; simp [hI4.i24, hI4.i3, c50, c51]
      have e2 : Ad.val ⟨25, 50, 3, 51⟩ m4.N = bM m n + j * n + l := by
        unfold Ad.val; simp [hI4.i25, hI4.i3, c50, c51]
      have c1 := cell_lt' hj hl
      have z : m4.R 16 = eta n := by
        rw [hF 16 (by unfold Reg; omega) (by omega), F3' 16 (by unfold Reg; omega) (by omega),
          hC.ceta]
      have v1 : m4.R (bP m n + j * n + l) = Pm n e (rows m n) j l := by
        rw [hF _ (by unfold Reg; omega) (by omega), P3 j hj l hl]
      refine ⟨by rw [run_mfin _ _ _ _ e1 e2 (by omega) (by omega), z, h30, v1],
        fun a ha hne => frame_code _ _ _ _ ha (fun y hy => ?_)⟩
      simp only [mfin, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inr (by simp only [RI.dst, e2]; exact hne))
  refine H.seq s3 (fun m4 ⟨v4, F4, N4⟩ => ?_)
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  have P4 : ∀ j < n, ∀ l < n, m4.R (bP m n + j * n + l) = Pm n e (rows m n) j l := by
    intro j hj l hl
    have := cell_lt' hj hl
    rw [F4 _ (by unfold Reg; omega) (by omega), P3 j hj l hl]
  have M4 : ∀ j l : Fin n, m4.R (bM m n + j * n + l) = (Hp st Hm * Pmat A st g) j l := by
    intro j l
    rw [v4 j j.isLt l l.isLt, Matrix.mul_apply]
    have h1 : ∀ k : Fin n, Hp st Hm j k * Pmat A st g k l
        = m1.R (bH m n + j * n + k) * m1.R (bV m n + j) * m1.R (bV m n + k)
            * Pm n e (rows m n) k l
          + (if j = k then eta n * Pm n e (rows m n) k l else 0) := by
      intro k
      rw [hH, hV, hV]
      unfold Hp Pmat
      rw [← he, ← hrows, add_mul, ite_mul, zero_mul]
    rw [sum_congr rfl (fun k _ => h1 k), sum_add_distrib, sum_ite_eq univ j, if_pos (mem_univ _),
      ← Fin.sum_univ_eq_sum_range (fun k => m1.R (bH m n + j * n + k) * m1.R (bV m n + j)
        * m1.R (bV m n + k) * Pm n e (rows m n) k l) n]
  -- Q
  have s5 := matS_spec (m := m) (n := n) 3 n (bQ m n) 2 1 qterm qfin
    (fun j l k => Pm n e (rows m n) j k * m4.R (bM m n + k * n + l))
    (fun j l => (∑ k ∈ range n, Pm n e (rows m n) j k * m4.R (bM m n + k * n + l))
      - Pm n e (rows m n) j l)
    (by decide) m4 hI4 hI4.i3 (by omega) (by simp [qterm, RI.ok, Ad.ok])
    (by simp [qfin, RI.ok, Ad.ok]) (by simp [qterm, cost, RI.cost])
    (by simp [qfin, cost, RI.cost])
    (fun j hj l hl k hk m5 hI5 c50 c51 c52 hF => by
      have e1 : Ad.val ⟨24, 50, 3, 52⟩ m5.N = bP m n + j * n + k := by
        unfold Ad.val; simp [hI5.i24, hI5.i3, c50, c52]
      have e2 : Ad.val ⟨25, 52, 3, 51⟩ m5.N = bM m n + k * n + l := by
        unfold Ad.val; simp [hI5.i25, hI5.i3, c52, c51]
      have c1 := cell_lt' hj hk
      have c2 := cell_lt' hk hl
      have v1 : m5.R (bP m n + j * n + k) = Pm n e (rows m n) j k := by
        rw [hF _ (by unfold Reg; omega) (by omega), P4 j hj k hk]
      have v2' : m5.R (bM m n + k * n + l) = m4.R (bM m n + k * n + l) :=
        hF _ (by unfold Reg; omega) (by omega)
      refine ⟨by rw [run_qterm _ _ _ _ e1 e2 (by omega) (by omega), v1, v2'],
        fun a ha => frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)⟩
      simp only [qterm, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;> omega)
    (fun j hj l hl m5 hI5 c50 c51 hF h30 => by
      have e1 : Ad.val ⟨24, 50, 3, 51⟩ m5.N = bP m n + j * n + l := by
        unfold Ad.val; simp [hI5.i24, hI5.i3, c50, c51]
      have e2 : Ad.val ⟨18, 50, 3, 51⟩ m5.N = bQ m n + j * n + l := by
        unfold Ad.val; simp [hI5.i18, hI5.i3, c50, c51]
      have c1 := cell_lt' hj hl
      have v1 : m5.R (bP m n + j * n + l) = Pm n e (rows m n) j l := by
        rw [hF _ (by unfold Reg; omega) (by omega), P4 j hj l hl]
      refine ⟨by rw [run_qfin _ _ _ _ e1 e2 (by omega) (by omega), h30, v1],
        fun a ha hne => frame_code _ _ _ _ ha (fun y hy => ?_)⟩
      simp only [qfin, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inl (by simp only [RI.dst]; unfold Reg; omega)
      · exact Or.inr (by simp only [RI.dst, e2]; exact hne))
  refine H.seq s5 (fun m5 ⟨v5, F5, N5⟩ => ?_)
  have hI5 : Idx m n m5.N := hI4.congr (fun x hx => N5 x (by omega))
  have s6 := diagS_spec (m := m) (n := n) 18 (bQ m n) (by decide) (by omega) m5 hI5 hI5.i18
    (by rw [F5 11 (by unfold Reg; omega) (by omega), F4 11 (by unfold Reg; omega) (by omega),
      F3' 11 (by unfold Reg; omega) (by omega), hC.c1]) _ v5
  refine s6.mono (fun m6 ⟨v6, F6, N6⟩ => ⟨?_, ?_, ?_, ?_⟩) le_rfl
  · intro j l
    have := cell_lt' j.isLt l.isLt
    rw [F6 _ (by unfold Reg; omega) (by omega), F5 _ (by unfold Reg; omega) (by omega),
      P4 j j.isLt l l.isLt]
    rfl
  · intro j l
    rw [v6 j j.isLt l l.isLt]
    unfold Qm
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
    have h1 : ∑ k : Fin n, Pmat A st g j k * (Hp st Hm * Pmat A st g) k l
        = ∑ k ∈ range n, Pm n e (rows m n) j k * m4.R (bM m n + k * n + l) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => Pm n e (rows m n) j k
        * m4.R (bM m n + k * n + l)) n]
      refine sum_congr rfl fun k _ => ?_
      rw [M4 k l]
      rfl
    rw [h1]
    have h2 : Pmat A st g j l = Pm n e (rows m n) j l := rfl
    have h3 : (1 : Matrix (Fin n) (Fin n) ℝ) j l = if (j : ℕ) = l then 1 else 0 := by
      rw [Matrix.one_apply]; simp only [Fin.ext_iff]
    rw [h2, h3]
    ring
  · intro a ha h1 h2
    have h3 : ¬ (bM m n ≤ a ∧ a < bM m n + n * n) := by omega
    have h4 : ¬ (bP m n ≤ a ∧ a < bP m n + n * n) := by omega
    rw [F6 a ha h2, F5 a ha h2, F4 a ha h3, F3' a ha h4]
  · intro x hx
    rw [N6 x hx, N5 x hx, N4 x hx, N3 x hx, N2 x hx]

/-! ### The direction: `g2` -/

def hS : Stmt :=
  forN 50 3 (.seq (code [.const 30 0]) (.seq (forN 51 3
    (code [.load 31 ⟨24, 50, 3, 51⟩, .load 32 ⟨19, 0, 0, 51⟩, .mul 33 31 32, .add 30 30 33]))
    (code [.store ⟨20, 0, 0, 50⟩ 30])))

def maxBody : Stmt :=
  .seq (code [.load 31 ⟨20, 0, 0, 50⟩])
    (.seq (.ite (.rlt 31 10) (code [.sub 31 10 31]) .skip)
      (.ite (.rlt 21 31) (code [.add 21 31 10]) .skip))

def maxS : Stmt := .seq (code [.const 21 0]) (forN 50 3 maxBody)

def divS (r : ℕ) : Stmt :=
  forN 50 3 (code [.load 31 ⟨20, 0, 0, 50⟩, .div 32 31 r, .store ⟨20, 0, 0, 50⟩ 32])

def normS : Stmt :=
  .seq (code [.const 22 0]) (forN 50 3
    (code [.load 31 ⟨20, 0, 0, 50⟩, .mul 32 31 31, .add 22 22 32]))

def halveS : Stmt :=
  .loop (.rlt 11 22) (.seq (.op (.nadd 31 31 1)) (.seq (divS 17) normS))

def g2 : Stmt := .seq hS (.seq maxS (.seq (divS 21) (.seq (.op (.nconst 31 0)) (.seq normS halveS))))

lemma divS_spec (r : ℕ) (hr : r ∈ [17, 21]) (m1 : Mem) (hI : Idx m n m1.N) (h : ℕ → ℝ) (d : ℝ)
    (hd : m1.R r = d) (hh : ∀ j < n, m1.R (bh m n + j) = h j) :
    H (divS r) m1 (fun m2 => (∀ j < n, m2.R (bh m n + j) = h j / d) ∧
      (∀ a, ¬ (31 ≤ a ∧ a < 33) → ¬ (bh m n ≤ a ∧ a < bh m n + n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * 1) := by
  have bs := bases m n
  have hr' : r = 17 ∨ r = 21 := by simpa using hr
  have main := H_map1 (c := 50) (bnd := 3) (K := n) (r := 1)
    (body := code [.load 31 ⟨20, 0, 0, 50⟩, .div 32 31 r, .store ⟨20, 0, 0, 50⟩ 32])
    (fun j => bh m n + j) (fun j => h j / d) (fun a => 31 ≤ a ∧ a < 33) (by decide) (by decide)
    m1 hI.i0 hI.i1 hI.i3 (fun i _ j _ e => by omega) (fun i _ => by omega)
    (fun j hj m2 hc hN hF => by
      have e : Ad.val ⟨20, 0, 0, 50⟩ m2.N = bh m n + j := by
        unfold Ad.val; simp [hN 20 (by decide), hN 0 (by decide), hI.i20, hI.i0, hc]
      have a1 : m2.R (bh m n + j) = h j := by
        rw [hF _ (by omega) (fun i hi => by omega), hh j hj]
      have a2 : m2.R r = d := by
        rw [hF r (by omega) (fun i hi => by omega), hd]
      have r1 : r ≠ 31 := by omega
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI.i0])
        (by rw [hN 1 (by decide), hI.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m3 R3 N3 => ⟨?_, fun a ha hne => ?_, fun x hx => N3 x (by omega)⟩)
      · rw [R3]
        simp (disch := omega) [run, List.foldl, RI.sem, e, a1, a2, Function.update_self,
          Function.update_of_ne]
      · rw [R3]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp only [RI.dst, e] <;> omega)
  exact main.mono (fun m2 ⟨v, F, N⟩ => ⟨v, fun a ha hne => F a ha (fun i hi e => by omega), N⟩)
    le_rfl

lemma normS_spec (m1 : Mem) (hI : Idx m n m1.N) (h : ℕ → ℝ)
    (hh : ∀ j < n, m1.R (bh m n + j) = h j) :
    H normS m1 (fun m2 => m2.R 22 = ∑ j ∈ range n, h j * h j ∧
      (∀ a, ¬ (a = 22 ∨ a = 31 ∨ a = 32) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * 2) := by
  have bs := bases m n
  have s0 : H (code [.const 22 0]) m1 (fun m2 => m2.R 22 = 0 ∧
      (∀ a, a ≠ 22 → m2.R a = m1.R a) ∧ ∀ x < 100, m2.N x = m1.N x) 0 := by
    refine H_codeK (c := 50) (by simp [RI.ok]) hI.i0 hI.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m2 R2 N2 => ⟨?_, fun a ha => ?_, N2⟩)
    · rw [R2]; simp [run, RI.sem]
    · rw [R2]; simp [run, RI.sem, Function.update_of_ne ha]
  unfold normS
  refine (H.seq (r2 := n * 2) s0 (fun m2 ⟨z, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have main := H_forR (c := 50) (bnd := 3) (K := n) (r := 2)
    (body := code [.load 31 ⟨20, 0, 0, 50⟩, .mul 32 31 31, .add 22 22 32])
    (fun k R => R 22 = ∑ j ∈ range k, h j * h j ∧
      ∀ a, ¬ (a = 22 ∨ a = 31 ∨ a = 32) → R a = m2.R a) (by decide) (by decide) m2
    hI2.i0 hI2.i1 hI2.i3 ⟨by simpa using z, fun _ _ => rfl⟩
    (fun j hj m3 ⟨J1, J2⟩ hc hN => by
      have e : Ad.val ⟨20, 0, 0, 50⟩ m3.N = bh m n + j := by
        unfold Ad.val; simp [hN 20 (by decide), hN 0 (by decide), hI2.i20, hI2.i0, hc]
      have a1 : m3.R (bh m n + j) = h j := by
        rw [J2 _ (by omega), F2 _ (by omega), hh j hj]
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hI2.i0])
        (by rw [hN 1 (by decide), hI2.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m4 R4 N4 => ⟨⟨?_, fun a ha => ?_⟩, fun x hx => N4 x (by omega)⟩)
      · rw [R4, sum_range_succ, ← J1]
        simp (disch := omega) [run, List.foldl, RI.sem, e, a1, Function.update_self,
          Function.update_of_ne]
      · rw [R4, ← J2 a ha]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp only [RI.dst] <;> omega)
  exact main.mono (fun m3 ⟨⟨v, F⟩, N⟩ => ⟨v, fun a ha => by rw [F a ha, F2 a (by omega)],
    fun x hx => by rw [N x hx, N2 x (by omega)]⟩) le_rfl

lemma maxS_spec (m1 : Mem) (hI : Idx m n m1.N) (h10 : m1.R 10 = 0) (h : ℕ → ℝ)
    (hh : ∀ j < n, m1.R (bh m n + j) = h j) :
    H maxS m1 (fun m2 => ((∀ j < n, |h j| ≤ m2.R 21) ∧
        (m2.R 21 = 0 ∨ ∃ j < n, |h j| = m2.R 21)) ∧
      (∀ a, ¬ (a = 21 ∨ a = 31) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (n * 4) := by
  have bs := bases m n
  have s0 : H (code [.const 21 0]) m1 (fun m2 => m2.R 21 = 0 ∧
      (∀ a, a ≠ 21 → m2.R a = m1.R a) ∧ ∀ x < 100, m2.N x = m1.N x) 0 := by
    refine H_codeK (c := 50) (by simp [RI.ok]) hI.i0 hI.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m2 R2 N2 => ⟨?_, fun a ha => ?_, N2⟩)
    · rw [R2]; simp [run, RI.sem]
    · rw [R2]; simp [run, RI.sem, Function.update_of_ne ha]
  unfold maxS
  refine (H.seq (r2 := n * 4) s0 (fun m2 ⟨z, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have main := H_forR (c := 50) (bnd := 3) (K := n) (r := 4) (body := maxBody)
    (fun k R => ((∀ j < k, |h j| ≤ R 21) ∧ 0 ≤ R 21 ∧ (R 21 = 0 ∨ ∃ j < k, |h j| = R 21)) ∧
      ∀ a, ¬ (a = 21 ∨ a = 31) → R a = m2.R a) (by decide) (by decide) m2
    hI2.i0 hI2.i1 hI2.i3
    ⟨⟨fun j hj => absurd hj (Nat.not_lt_zero _), le_of_eq z.symm, Or.inl z⟩, fun _ _ => rfl⟩
    (fun k hk m3 ⟨⟨J1, J0, J2⟩, J3⟩ hc hN => by
      have z0 : m3.N 0 = 0 := by rw [hN 0 (by decide), hI2.i0]
      have o1 : m3.N 1 = 1 := by rw [hN 1 (by decide), hI2.i1]
      have e : Ad.val ⟨20, 0, 0, 50⟩ m3.N = bh m n + k := by
        unfold Ad.val; simp [hN 20 (by decide), hN 0 (by decide), hI2.i20, hI2.i0, hc]
      have a1 : m3.R (bh m n + k) = h k := by
        rw [J3 _ (by omega), F2 _ (by omega), hh k hk]
      have r10 : m3.R 10 = 0 := by rw [J3 10 (by omega), F2 10 (by omega), h10]
      have s1 : H (code [.load 31 ⟨20, 0, 0, 50⟩]) m3 (fun m4 => m4.R 31 = h k ∧
          (∀ a, a ≠ 31 → m4.R a = m3.R a) ∧ ∀ x < 100, m4.N x = m3.N x) 0 := by
        refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) z0 o1 (by simp [cost, RI.cost])
          (by decide) (fun m4 R4 N4 => ⟨?_, fun a ha => ?_, N4⟩)
        · rw [R4]; simp [run, RI.sem, e, a1]
        · rw [R4]; simp [run, RI.sem, Function.update_of_ne ha]
      unfold maxBody
      refine (H.seq (r2 := 4) s1 (fun m4 ⟨v4, F4, N4⟩ => ?_)).mono (fun _ h => h) (by omega)
      have z4 : m4.N 0 = 0 := by rw [N4 0 (by decide), z0]
      have o4 : m4.N 1 = 1 := by rw [N4 1 (by decide), o1]
      have s2 : H (.ite (.rlt 31 10) (code [.sub 31 10 31]) .skip) m4 (fun m5 => m5.R 31 = |h k| ∧
          (∀ a, a ≠ 31 → m5.R a = m4.R a) ∧ ∀ x < 100, m5.N x = m4.N x) 2 := by
        have r104 : m4.R 10 = 0 := by rw [F4 10 (by decide), r10]
        refine (H.ite (r := 1) (fun hc' => ?_) (fun hc' => ?_)).mono (fun _ h => h)
          (by simp [Cond.cost])
        · have neg : h k < 0 := by simpa only [Cond.holds, v4, r104] using hc'
          refine H_codeK (c := 50) (by simp [RI.ok]) z4 o4 (by simp [cost, RI.cost])
            (by decide) (fun m5 R5 N5 => ⟨?_, fun a ha => ?_, N5⟩)
          · rw [R5]; simp [run, RI.sem, v4, r104, abs_of_neg neg]
          · rw [R5]; simp [run, RI.sem, Function.update_of_ne ha]
        · have nn : 0 ≤ h k := by
            simpa only [Cond.holds, v4, r104, not_lt] using hc'
          exact H.skip ⟨⟨by rw [v4, abs_of_nonneg nn], fun _ _ => rfl, fun _ _ => rfl⟩,
            by rw [z4, o4]; exact Nat.one_pos⟩
      refine H.seq (r1 := 2) (r2 := 2) s2 (fun m5 ⟨v5, F5, N5⟩ => ?_)
      have z5 : m5.N 0 = 0 := by rw [N5 0 (by decide), z4]
      have o5 : m5.N 1 = 1 := by rw [N5 1 (by decide), o4]
      have r105 : m5.R 10 = 0 := by rw [F5 10 (by decide), F4 10 (by decide), r10]
      have r215 : m5.R 21 = m3.R 21 := by rw [F5 21 (by decide), F4 21 (by decide)]
      have fin : ∀ m6 : Mem, m6.R 21 = max (m3.R 21) |h k| →
          (∀ a, ¬ (a = 21 ∨ a = 31) → m6.R a = m5.R a) →
          (∀ x < 100, m6.N x = m5.N x) →
          (((∀ j < k + 1, |h j| ≤ m6.R 21) ∧ 0 ≤ m6.R 21 ∧
            (m6.R 21 = 0 ∨ ∃ j < k + 1, |h j| = m6.R 21)) ∧
            ∀ a, ¬ (a = 21 ∨ a = 31) → m6.R a = m2.R a) ∧ ∀ x ≤ 50, m6.N x = m3.N x := by
        intro m6 v6 F6 N6
        refine ⟨⟨⟨fun j hj => ?_, ?_, ?_⟩, fun a ha => ?_⟩, fun x hx => ?_⟩
        · rw [v6]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | h'
          · exact (J1 j h').trans (le_max_left _ _)
          · subst h'; exact le_max_right _ _
        · rw [v6]; exact J0.trans (le_max_left _ _)
        · rw [v6]
          rcases le_total |h k| (m3.R 21) with h' | h'
          · rw [max_eq_left h']
            rcases J2 with h2 | ⟨j, hj, h2⟩
            · exact Or.inl h2
            · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, h2⟩
          · rw [max_eq_right h']
            exact Or.inr ⟨k, Nat.lt_succ_self _, rfl⟩
        · rw [F6 a ha, F5 a (by omega), F4 a (by omega), J3 a ha]
        · rw [N6 x (by omega), N5 x (by omega), N4 x (by omega)]
      refine (H.ite (r := 1) (fun hc' => ?_) (fun hc' => ?_)).mono (fun _ h => h)
        (by simp [Cond.cost])
      · have lt : m3.R 21 < |h k| := by simpa only [Cond.holds, v5, r215] using hc'
        refine H_codeK (c := 50) (by simp [RI.ok]) z5 o5 (by simp [cost, RI.cost])
          (by decide) (fun m6 R6 N6 => fin m6 ?_ (fun a ha => ?_) N6)
        · rw [R6]; simp [run, RI.sem, v5, r105, max_eq_right lt.le]
        · rw [R6]
          have : a ≠ 21 := fun e => ha (Or.inl e)
          simp [run, RI.sem, Function.update_of_ne this]
      · have le : |h k| ≤ m3.R 21 := by
          simpa only [Cond.holds, v5, r215, not_lt] using hc'
        refine H.skip ⟨fin m5 (by rw [r215, max_eq_left le]) (fun _ _ => rfl) (fun _ _ => rfl),
          by rw [z5, o5]; exact Nat.one_pos⟩)
  exact main.mono (fun m3 ⟨⟨⟨v1, _, v2⟩, F⟩, N⟩ => ⟨⟨v1, v2⟩,
    fun a ha => by rw [F a ha, F2 a (by omega)], fun x hx => by rw [N x hx, N2 x (by omega)]⟩)
    le_rfl

def hCost (n : ℕ) : ℕ := n * (n * 2)

lemma hS_spec (m1 : Mem) (hI : Idx m n m1.N) (P : ℕ → ℕ → ℝ) (z : ℕ → ℝ)
    (hP : ∀ j < n, ∀ l < n, m1.R (bP m n + j * n + l) = P j l)
    (hz : ∀ l < n, m1.R (bz m n + l) = z l) :
    H hS m1 (fun m2 => (∀ j < n, m2.R (bh m n + j) = ∑ l ∈ range n, P j l * z l) ∧
      (∀ a, ¬ Reg a → ¬ (bh m n ≤ a ∧ a < bh m n + n) → m2.R a = m1.R a) ∧
      ∀ x < 50, m2.N x = m1.N x) (hCost n) := by
  have bs := bases m n
  have bsh : bh m n = bz m n + n := rfl
  have bsE : bE m n = bh m n + n := rfl
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have bsP : bP m n = bN m n + rows m n := rfl
  have main := H_map1 (c := 50) (bnd := 3) (K := n) (r := n * 2)
    (body := .seq (code [.const 30 0]) (.seq (forN 51 3
      (code [.load 31 ⟨24, 50, 3, 51⟩, .load 32 ⟨19, 0, 0, 51⟩, .mul 33 31 32, .add 30 30 33]))
      (code [.store ⟨20, 0, 0, 50⟩ 30])))
    (fun j => bh m n + j) (fun j => ∑ l ∈ range n, P j l * z l) Reg (by decide) (by decide)
    m1 hI.i0 hI.i1 hI.i3 (fun i _ j _ e => by omega) (fun i _ => by unfold Reg; omega)
    (fun j hj m2 hc hN hF => by
      have hI2 : Idx m n m2.N := hI.congr (fun x hx => hN x (by omega))
      refine (H.seq (r2 := n * 2 + 0) (const30 m2 hI2.i0 hI2.i1)
        (fun m3 ⟨z3, F3, N3⟩ => ?_)).mono (fun _ h => h) (by omega)
      have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
      have s1 := H_sum (c := 51) (bnd := 3) (K := n) (r := 2)
        (body := code [.load 31 ⟨24, 50, 3, 51⟩, .load 32 ⟨19, 0, 0, 51⟩, .mul 33 31 32,
          .add 30 30 33]) 30 (by decide) (fun l => P j l * z l) (by decide) (by decide) m3
        hI3.i0 hI3.i1 hI3.i3 z3
        (fun l hl m4 hcl hN4 hF4 => by
          have e1 : Ad.val ⟨24, 50, 3, 51⟩ m4.N = bP m n + j * n + l := by
            unfold Ad.val
            simp [hN4 24 (by decide), hN4 50 (by decide), hN4 3 (by decide), hI3.i24, hI3.i3,
              N3 50 (by decide), hc, hcl]
          have e2 : Ad.val ⟨19, 0, 0, 51⟩ m4.N = bz m n + l := by
            unfold Ad.val
            simp [hN4 19 (by decide), hN4 0 (by decide), hI3.i19, hI3.i0, hcl]
          have c1 := cell_lt' hj hl
          have a1 : m4.R (bP m n + j * n + l) = P j l := by
            rw [hF4 _ (by unfold Reg; omega), F3 _ (by omega),
              hF _ (by unfold Reg; omega) (fun i hi => by omega), hP j hj l hl]
          have a2 : m4.R (bz m n + l) = z l := by
            rw [hF4 _ (by unfold Reg; omega), F3 _ (by omega),
              hF _ (by unfold Reg; omega) (fun i hi => by omega), hz l hl]
          refine H_codeK (c := 51) (by simp [RI.ok, Ad.ok]) (by rw [hN4 0 (by decide), hI3.i0])
            (by rw [hN4 1 (by decide), hI3.i1]) (by simp [cost, RI.cost]) (by decide)
            (fun m5 R5 N5 => ⟨?_, fun a ha => ?_, fun x hx => N5 x (by omega)⟩)
          · rw [R5]
            simp (disch := omega) [run, List.foldl, RI.sem, e1, e2, a1, a2, Function.update_self,
              Function.update_of_ne]
          · rw [R5]
            refine frame_code _ _ _ _ ha (fun y hy => Or.inl ?_)
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> unfold Reg <;> omega)
      refine H.seq s1 (fun m4 ⟨v4, F4, N4⟩ => ?_)
      have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
      have e : Ad.val ⟨20, 0, 0, 50⟩ m4.N = bh m n + j := by
        unfold Ad.val
        simp [hI4.i20, hI4.i0, N4 50 (by decide), N3 50 (by decide), hc]
      refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI4.i0 hI4.i1 (by simp [cost, RI.cost])
        (by decide) (fun m5 R5 N5 => ⟨?_, fun a ha hne => ?_, fun x hx => ?_⟩)
      · rw [R5]
        simp only [run, List.foldl, RI.sem, e, Function.update_self]
        exact v4
      · rw [R5]
        simp only [run, List.foldl, RI.sem, e, Function.update_of_ne hne]
        rw [F4 a ha, F3 a (by unfold Reg at ha; omega)]
      · rw [N5 x (by omega), N4 x (by omega), N3 x (by omega)])
  exact main.mono (fun m2 ⟨v, F, N⟩ => ⟨v, fun a ha hne => F a ha (fun i hi e => by omega), N⟩)
    le_rfl

def g2Cost (n : ℕ) : ℕ :=
  hCost n + (n * 4 + (n * 1 + (0 + (n * 2 + (n * (n * 1 + n * 2 + 1) + 1)))))

lemma g2_spec (m1 : Mem) (hI : Idx m n m1.N) (h10 : m1.R 10 = 0) (h11 : m1.R 11 = 1)
    (h17 : m1.R 17 = 2) (P : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (hP : ∀ j l : Fin n, m1.R (bP m n + j * n + l) = P j l)
    (hz : ∀ l : Fin n, m1.R (bz m n + l) = z l) (h0 : P *ᵥ z ≠ 0) :
    H g2 m1 (fun m' => ∃ (h : Fin n → ℝ) (c : ℝ), 0 < c ∧ (∀ j, h j = c * (P *ᵥ z) j) ∧
      1 / 4 ≤ ∑ j, h j ^ 2 ∧ ∑ j, h j ^ 2 ≤ 1 ∧ ∀ j : Fin n, m'.R (bh m n + j) = h j)
      (g2Cost n) := by
  have bs := bases m n
  have bsh : bh m n = bz m n + n := rfl
  set v : ℕ → ℝ := ext (P *ᵥ z) with hv
  unfold g2 g2Cost
  have s1 := hS_spec (m := m) (n := n) m1 hI
    (fun j l => if h : j < n ∧ l < n then P ⟨j, h.1⟩ ⟨l, h.2⟩ else 0) (ext z)
    (fun j hj l hl => by rw [dif_pos ⟨hj, hl⟩]; exact hP ⟨j, hj⟩ ⟨l, hl⟩)
    (fun l hl => by rw [hz ⟨l, hl⟩]; simp [ext, hl])
  refine H.seq s1 (fun m2 ⟨v2, F2, N2⟩ => ?_)
  have hI2 : Idx m n m2.N := hI.congr (fun x hx => N2 x (by omega))
  have V2 : ∀ j < n, m2.R (bh m n + j) = v j := by
    intro j hj
    rw [v2 j hj, hv]
    have : ext (P *ᵥ z) j = (P *ᵥ z) ⟨j, hj⟩ := by simp [ext, hj]
    rw [this]
    unfold mulVec dotProduct
    rw [← Fin.sum_univ_eq_sum_range (fun l =>
      (if h : j < n ∧ l < n then P ⟨j, h.1⟩ ⟨l, h.2⟩ else 0) * ext z l) n]
    refine sum_congr rfl fun l _ => ?_
    rw [dif_pos ⟨hj, l.isLt⟩, ext_fin]
  have c10 : m2.R 10 = 0 := by rw [F2 10 (by unfold Reg; omega) (by omega), h10]
  refine H.seq (maxS_spec m2 hI2 c10 v V2) (fun m3 ⟨⟨mx1, mx2⟩, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr (fun x hx => N3 x (by omega))
  set M := m3.R 21 with hM
  have Mpos : 0 < M ∧ ∃ j < n, |v j| = M := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
    have vi : v i ≠ 0 := by simpa [hv] using hi
    have : 0 < M := lt_of_lt_of_le (abs_pos.2 vi) (mx1 i i.isLt)
    rcases mx2 with h | h
    · exact absurd h this.ne'
    · exact ⟨this, h⟩
  obtain ⟨Mp, j0, hj0, hj0M⟩ := Mpos
  have V3 : ∀ j < n, m3.R (bh m n + j) = v j := fun j hj => by
    rw [F3 _ (by omega), V2 j hj]
  refine H.seq (divS_spec 21 (by simp) m3 hI3 v M hM.symm V3) (fun m4 ⟨v4, F4, N4⟩ => ?_)
  have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
  set w : ℕ → ℝ := fun j => v j / M with hw
  set S0 := ∑ j ∈ range n, w j * w j with hS0
  have w1 : ∀ j < n, w j * w j ≤ 1 := by
    intro j hj
    have h1 : |w j| ≤ 1 := by
      simp only [hw, abs_div, abs_of_pos Mp]
      rw [div_le_one Mp]; exact mx1 j hj
    have := abs_le.1 h1
    nlinarith [this.1, this.2]
  have S0le : S0 ≤ n := by
    have : S0 ≤ ∑ _j ∈ range n, (1 : ℝ) := sum_le_sum fun j hj => w1 j (mem_range.1 hj)
    simpa using this
  have S0ge : 1 ≤ S0 := by
    have h1 : w j0 * w j0 = 1 := by
      have : |w j0| = 1 := by
        simp only [hw, abs_div, abs_of_pos Mp, hj0M]
        exact div_self Mp.ne'
      rw [← abs_mul_abs_self, this, one_mul]
    rw [← h1]
    exact single_le_sum (f := fun j => w j * w j) (fun _ _ => mul_self_nonneg _)
      (mem_range.2 hj0)
  have s4 : H (.op (.nconst 31 0)) m4 (fun m5 => m5.R = m4.R ∧ m5.N 31 = 0 ∧
      ∀ x, x ≠ 31 → m5.N x = m4.N x) 0 := by
    refine ⟨_, _, _, Exec.op _ m4, le_rfl, rfl, by simp [Op.eff], fun x hx => ?_⟩
    simp [Op.eff, Function.update_of_ne hx]
  refine H.seq s4 (fun m5 ⟨R5, k5, N5⟩ => ?_)
  have idx31 : ∀ (m' m'' : Mem), Idx m n m''.N → (∀ x < 30, m'.N x = m''.N x) → Idx m n m'.N :=
    fun _ _ h e => h.congr e
  have hI5 : Idx m n m5.N := idx31 _ _ hI4 (fun x hx => N5 x (by omega))
  have V5 : ∀ j < n, m5.R (bh m n + j) = w j := fun j hj => by rw [R5]; exact v4 j hj
  refine H.seq (normS_spec m5 hI5 w V5) (fun m6 ⟨v6, F6, N6⟩ => ?_)
  have hI6 : Idx m n m6.N := hI5.congr (fun x hx => N6 x (by omega))
  -- the halving loop
  set I : Mem → Prop := fun m' => Idx m n m'.N ∧ m'.N 31 ≤ n ∧ m'.R 11 = 1 ∧ m'.R 17 = 2 ∧
    (∀ j < n, m'.R (bh m n + j) = w j / 2 ^ (m'.N 31)) ∧
    m'.R 22 = S0 / 4 ^ (m'.N 31) ∧ (1 / 4 ≤ m'.R 22) with hI
  have const : ∀ a, (a = 11 ∨ a = 17) → m6.R a = m1.R a := by
    intro a ha
    rw [F6 a (by omega), R5, F4 a (by omega) (by omega), F3 a (by omega),
      F2 a (by unfold Reg; omega) (by omega)]
  have I6 : I m6 := by
    have k6 : m6.N 31 = 0 := by rw [N6 31 (by decide), k5]
    refine ⟨hI6, by omega, by rw [const 11 (Or.inl rfl), h11], by rw [const 17 (Or.inr rfl), h17],
      fun j hj => ?_, by rw [v6, k6, ← hS0]; simp, by rw [v6, ← hS0]; linarith⟩
    rw [k6, pow_zero, div_one, F6 _ (by omega), V5 j hj]
  have L := H.loop (c := .rlt 11 22) (body := .seq (.op (.nadd 31 31 1)) (.seq (divS 17) normS))
    (I := I) (μ := fun m' => n - m'.N 31) (r := n * 1 + n * 2)
    (fun m' h => by rw [h.1.i0, h.1.i1]; exact Nat.one_pos)
    (fun m7 h hc => by
      obtain ⟨h7, kn, c11, c17, V7, s7, low⟩ := h
      have big : 1 < m7.R 22 := by simpa only [Cond.holds, c11] using hc
      set k := m7.N 31 with hk
      have klt : k < n := by
        rw [s7] at big
        have h4 : (4 : ℝ) ^ k < S0 := by
          rwa [lt_div_iff₀ (by positivity), one_mul] at big
        have h5 : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
        have h6 : (4 : ℝ) ^ k < n := lt_of_lt_of_le h4 S0le
        have h7 : 4 ^ k < n := by exact_mod_cast h6
        omega
      have t1 : H (.op (.nadd 31 31 1)) m7 (fun m8 => m8.R = m7.R ∧ m8.N 31 = k + 1 ∧
          ∀ x, x ≠ 31 → m8.N x = m7.N x) 0 := by
        refine ⟨_, _, _, Exec.op _ m7, le_rfl, rfl, by simp [Op.eff, h7.i1, ← hk], fun x hx => ?_⟩
        simp [Op.eff, Function.update_of_ne hx]
      refine (H.seq (r2 := n * 1 + n * 2) t1 (fun m8 ⟨R8, k8, N8⟩ => ?_)).mono (fun _ h => h)
        (by omega)
      have hI8 : Idx m n m8.N := idx31 _ _ h7 (fun x hx => N8 x (by omega))
      refine H.seq (divS_spec 17 (by simp) m8 hI8 (fun j => w j / 2 ^ k) 2 (by rw [R8, c17])
        (fun j hj => by rw [R8]; exact V7 j hj)) (fun m9 ⟨v9, F9, N9⟩ => ?_)
      have hI9 : Idx m n m9.N := hI8.congr (fun x hx => N9 x (by omega))
      have V9 : ∀ j < n, m9.R (bh m n + j) = w j / 2 ^ (k + 1) := fun j hj => by
        rw [v9 j hj, div_div, ← pow_succ]
      refine (normS_spec m9 hI9 (fun j => w j / 2 ^ (k + 1)) V9).mono
        (fun m10 ⟨v10, F10, N10⟩ => ?_) le_rfl
      have k10 : m10.N 31 = k + 1 := by rw [N10 31 (by decide), N9 31 (by decide), k8]
      have sum10 : m10.R 22 = S0 / 4 ^ (k + 1) := by
        rw [v10, hS0, sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [div_mul_div_comm, ← mul_pow]
        norm_num
      have c : ∀ a, (a = 11 ∨ a = 17) → m10.R a = m7.R a := fun a ha => by
        rw [F10 a (by omega), F9 a (by omega) (by omega), R8]
      have low10 : 1 / 4 ≤ m10.R 22 := by
        have : S0 / 4 ^ (k + 1) = m7.R 22 / 4 := by rw [s7, pow_succ, div_div]
        rw [sum10, this]
        linarith
      refine ⟨⟨hI9.congr (fun x hx => N10 x (by omega)), by omega,
        by rw [c 11 (Or.inl rfl), c11], by rw [c 17 (Or.inr rfl), c17],
        fun j hj => by rw [k10, F10 _ (by omega), V9 j hj], by rw [k10, sum10], low10⟩, ?_⟩
      rw [k10]; omega) m6 I6
  have mu6 : n - m6.N 31 ≤ n := Nat.sub_le _ _
  refine L.mono (fun m7 ⟨h, hc⟩ => ?_) (by
    simp only [Cond.cost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ mu6) _)
  obtain ⟨h7, kn, c11, c17, V7, s7, low⟩ := h
  have le1 : m7.R 22 ≤ 1 := by simpa only [Cond.holds, c11, not_lt] using hc
  set k := m7.N 31 with hk
  have hsum : ∑ j : Fin n, (w j / 2 ^ k) ^ 2 = m7.R 22 := by
    rw [s7, Fin.sum_univ_eq_sum_range (fun j => (w j / 2 ^ k) ^ 2) n, hS0, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul, pow_two (w j)]
    norm_num
  refine ⟨fun j => w j / 2 ^ k, 1 / (M * 2 ^ k), by positivity, fun j => ?_,
    by rw [hsum]; exact low, by rw [hsum]; exact le1, fun j => V7 j j.isLt⟩
  simp only [hw, hv, ext_fin]
  rw [div_div, one_div, inv_mul_eq_div]

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! Reading the listing of a state (with one more real appended). -/

namespace VecBalPoly.Dev.L21

open VecBalPoly MatMulTimeLP Finset Matrix
open Classical

variable {m n : ℕ}

lemma cell_lt'' {a b i j : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b := by
  have : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right _ hi
  have e : (i + 1) * b = i * b + b := by ring
  omega

/-! ### The input list -/

lemma length_vecToList (v : Fin n → ℝ) : (vecToList v).length = n := by simp [vecToList]

lemma matToList_succ {a b : ℕ} (M : Matrix (Fin (a + 1)) (Fin b) ℝ) :
    matToList M = vecToList (M 0) ++ matToList (fun i => M i.succ) := by
  unfold matToList
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

lemma length_matToList {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (matToList M).length = a * b := by
  induction a with
  | zero => simp [matToList]
  | succ a ih =>
      rw [matToList_succ, List.length_append, length_vecToList, ih (fun i => M i.succ)]
      ring

lemma get_vec (v : Fin n → ℝ) (j : Fin n) : (vecToList v).getD j 0 = v j := by
  rw [List.getD_eq_getElem _ _ (by rw [length_vecToList]; exact j.isLt)]
  simp [vecToList]

lemma get_mat {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) (j : Fin b) :
    (matToList M).getD (i * b + j) 0 = M i j := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
      rw [matToList_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [Fin.val_zero, Nat.zero_mul, Nat.zero_add,
          List.getD_append _ _ _ _ (by rw [length_vecToList]; exact j.isLt), get_vec]
      · rw [List.getD_append_right _ _ _ _ (by
          rw [length_vecToList, Fin.val_succ, Nat.succ_mul]; lia), length_vecToList,
          show (i'.succ : ℕ) * b + j - b = i' * b + j by
            rw [Fin.val_succ, Nat.succ_mul]; omega]
        exact ih (fun i => M i.succ) i'

/-- Read a block which follows `pre`. -/
lemma get_mid (pre blk suf : List ℝ) (o a : ℕ) (ho : pre.length = o) (ha : a < blk.length) :
    (pre ++ blk ++ suf).getD (o + a) 0 = blk.getD a 0 := by
  rw [List.getD_append _ _ _ _ (by rw [List.length_append]; lia),
    List.getD_append_right _ _ _ _ (by lia), show o + a - pre.length = a by lia]

noncomputable def inputL (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (ε : ℝ) : List ℝ :=
  stateLayout A st ++ [ε]

section Input

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (ε : ℝ)

lemma in_split : inputL A st ε
    = [(m : ℝ), (n : ℝ)] ++ matToList A ++ vecToList st.x
      ++ vecToList (fun j => if j ∈ st.V then (1 : ℝ) else 0)
      ++ matToList (Matrix.of fun i j => if j ∈ st.T i then (1 : ℝ) else 0) ++ vecToList st.c
      ++ vecToList st.r ++ [ε] := rfl

lemma length_inputL : (inputL A st ε).length = (3 + 2 * (m * n) + 2 * n + 2 * m) := by
  rw [in_split]
  simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
    List.length_nil]
  ring

lemma in_m : (inputL A st ε).getD 0 0 = (m : ℝ) := by simp [inputL, stateLayout, layout]

lemma in_n : (inputL A st ε).getD 1 0 = (n : ℝ) := by simp [inputL, stateLayout, layout]

lemma in_A (i : Fin m) (j : Fin n) :
    (inputL A st ε).getD (2 + (i * n + j)) 0 = A i j := by
  have h := cell_lt'' i.isLt j.isLt
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)],
    get_mid _ (matToList A) _ 2 _ rfl (by rw [length_matToList]; exact h), get_mat]

lemma in_x (j : Fin n) : (inputL A st ε).getD (2 + m * n + j) 0 = st.x j := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    get_mid _ (vecToList st.x) _ (2 + m * n) _ (by
      simp only [List.length_append, length_matToList, List.length_cons, List.length_nil])
      (by rw [length_vecToList]; exact j.isLt), get_vec]

lemma in_V (j : Fin n) :
    (inputL A st ε).getD (2 + m * n + n + j) 0 = if j ∈ st.V then 1 else 0 := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    get_mid _ (vecToList (fun j => if j ∈ st.V then (1 : ℝ) else 0)) _ (2 + m * n + n) _ (by
      simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_vecToList]; exact j.isLt), get_vec]

lemma in_T (i : Fin m) (j : Fin n) :
    (inputL A st ε).getD (2 + m * n + n + n + (i * n + j)) 0
      = if j ∈ st.T i then 1 else 0 := by
  have h := cell_lt'' i.isLt j.isLt
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _),
    get_mid _ (matToList (Matrix.of fun i j => if j ∈ st.T i then (1 : ℝ) else 0)) _
      (2 + m * n + n + n) _
      (by simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_matToList]; exact h), get_mat, Matrix.of_apply]

lemma in_c (i : Fin m) :
    (inputL A st ε).getD (2 + m * n + n + n + m * n + i) 0 = st.c i := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _ ++ _),
    get_mid _ (vecToList st.c) _ (2 + m * n + n + n + m * n) _
      (by simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_vecToList]; exact i.isLt), get_vec]

lemma in_r (i : Fin m) :
    (inputL A st ε).getD (2 + m * n + n + n + m * n + m + i) 0 = st.r i := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _ ++ _),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _ ++ _ ++ _),
    get_mid _ (vecToList st.r) _ (2 + m * n + n + n + m * n + m) _
      (by simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_vecToList]; exact i.isLt), get_vec]

lemma in_eps : (inputL A st ε).getD (2 + m * n + n + n + m * n + m + m) 0 = ε := by
  rw [in_split, List.getD_append_right _ _ _ _ (by
    simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
      List.length_nil]
    lia)]
  have : ∀ x, x = 0 → ([ε] : List ℝ).getD x 0 = ε := fun x hx => by rw [hx]; rfl
  apply this
  simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
    List.length_nil]
  lia

end Input

end VecBalPoly.Dev.L21
end

section
set_option autoImplicit false
set_option linter.all false

/-! The host program of Lemma 2.1 and the assembly. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P VecBalPoly.Dev.Reloc MatMulTimeLP Finset
  Matrix

open Classical

variable {m n : ℕ}

/-- The length of `stateLayout`. -/
def ell (m n : ℕ) : ℕ := 2 + 2 * (m * n) + 2 * n + 2 * m

/-! ### Evaluating blocks of index instructions -/

/-- Run index instructions on a table of known cell values. -/
def nev : List Op → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [], e => some e
  | .nconst i v :: l, e => nev l ((i, v) :: e)
  | .nadd i j k :: l, e =>
      (e.lookup j).bind fun a => (e.lookup k).bind fun b => nev l ((i, a + b) :: e)
  | .nsub i j k :: l, e =>
      (e.lookup j).bind fun a => (e.lookup k).bind fun b => nev l ((i, a - b) :: e)
  | _ :: _, _ => none

/-- The index cell written by an index instruction. -/
def dstN : Op → ℕ
  | .nconst i _ => i
  | .nadd i _ _ => i
  | .nsub i _ _ => i
  | _ => 0

def Agrees (e : List (ℕ × ℕ)) (N : ℕ → ℕ) : Prop := ∀ c v, e.lookup c = some v → N c = v

lemma Agrees.nil (N : ℕ → ℕ) : Agrees [] N := fun c v h => by simp at h

lemma Agrees.cons {e : List (ℕ × ℕ)} {N : ℕ → ℕ} (h : Agrees e N) {c v : ℕ} (hc : N c = v) :
    Agrees ((c, v) :: e) N := by
  intro x y hx
  rw [List.lookup_cons] at hx
  by_cases q : x = c
  · subst q; simp at hx; rw [hc, hx]
  · rw [beq_false_of_ne q] at hx; exact h x y hx

lemma Agrees.upd {e : List (ℕ × ℕ)} {N : ℕ → ℕ} (h : Agrees e N) (i v : ℕ) :
    Agrees ((i, v) :: e) (Function.update N i v) := by
  intro x y hx
  rw [List.lookup_cons] at hx
  by_cases q : x = i
  · subst q; simp at hx; rw [Function.update_self, hx]
  · rw [beq_false_of_ne q] at hx; rw [Function.update_of_ne q]; exact h x y hx

lemma nev_spec : ∀ (l : List Op) (e e' : List (ℕ × ℕ)) (m0 : Mem), nev l e = some e' →
    Agrees e m0.N → (effs l m0).R = m0.R ∧ Agrees e' (effs l m0).N ∧
      ∀ x, (∀ o ∈ l, dstN o ≠ x) → (effs l m0).N x = m0.N x := by
  intro l
  induction l with
  | nil =>
      intro e e' m0 h ha
      simp only [nev, Option.some.injEq] at h
      subst h
      exact ⟨rfl, ha, fun _ _ => rfl⟩
  | cons o l ih =>
      intro e e' m0 h ha
      have step : ∀ (i v : ℕ), dstN o = i → o.eff m0 = ⟨m0.R, Function.update m0.N i v⟩ →
          nev l ((i, v) :: e) = some e' →
          (effs (o :: l) m0).R = m0.R ∧ Agrees e' (effs (o :: l) m0).N ∧
            ∀ x, (∀ o' ∈ o :: l, dstN o' ≠ x) → (effs (o :: l) m0).N x = m0.N x := by
        intro i v hd he hn
        have q : effs (o :: l) m0 = effs l (o.eff m0) := rfl
        rw [q, he]
        obtain ⟨a, b, c⟩ := ih _ _ ⟨m0.R, Function.update m0.N i v⟩ hn (ha.upd i v)
        refine ⟨a, b, fun x hx => ?_⟩
        rw [c x (fun o' ho' => hx o' (List.mem_cons_of_mem _ ho'))]
        have : x ≠ i := fun w => hx o List.mem_cons_self (hd.trans w.symm)
        exact Function.update_of_ne this _ _
      cases o with
      | nconst i v => exact step i v rfl rfl h
      | nadd i j k =>
          simp only [nev, Option.bind_eq_some_iff] at h
          obtain ⟨a, ha1, b, hb1, h⟩ := h
          exact step i (a + b) rfl (by simp only [Op.eff, ha _ _ ha1, ha _ _ hb1]) h
      | nsub i j k =>
          simp only [nev, Option.bind_eq_some_iff] at h
          obtain ⟨a, ha1, b, hb1, h⟩ := h
          exact step i (a - b) rfl (by simp only [Op.eff, ha _ _ ha1, ha _ _ hb1]) h
      | rconst _ _ => simp [nev] at h
      | radd _ _ _ => simp [nev] at h
      | rsub _ _ _ => simp [nev] at h
      | rmul _ _ _ => simp [nev] at h
      | rdiv _ _ _ => simp [nev] at h
      | rload _ _ => simp [nev] at h
      | rstore _ _ => simp [nev] at h
      | nload _ _ => simp [nev] at h
      | nstore _ _ => simp [nev] at h

/-! ### Preparation -/

def lenS : Stmt :=
  .seq (mulN 4 2 3 40) (.seq (mulN 5 3 3 40)
    (RAM.block [.nadd 6 4 4, .nadd 6 6 3, .nadd 6 6 3, .nadd 6 6 2, .nadd 6 6 2, .nadd 6 6 1,
      .nadd 6 6 1, .nsub 7 6 1, .nsub 7 7 1, .nsub 8 6 1, .nadd 16 3 5, .nconst 15 101,
      .nadd 15 15 6, .nadd 15 15 16]))

def copyBody : Stmt :=
  RAM.block [.nsub 31 8 30, .nadd 32 31 31, .nadd 32 32 32, .rload 0 31, .nadd 33 32 1, .rstore 33 0,
    .nconst 34 403, .nadd 34 32 34, .rstore 34 0, .rconst 0 0, .nadd 35 33 1, .rstore 35 0]

def copyS : Stmt := forN 30 7 copyBody

def mS : Stmt :=
  .seq (RAM.block [.rconst 4 1, .rconst 0 0])
    (.seq (forN 30 2 (.op (.radd 0 0 4)))
      (RAM.block [.nconst 12 1, .rstore 12 0, .nconst 13 3, .rstore 13 0, .nconst 13 403,
        .rstore 13 0, .rconst 8 0, .nconst 14 2, .rstore 14 8]))

def nS : Stmt :=
  .seq (forN 30 3 (.op (.radd 8 8 4)))
    (RAM.block [.nconst 12 5, .rstore 12 8, .nconst 13 7, .rstore 13 8, .nconst 13 407,
      .rstore 13 8, .rconst 12 0, .nconst 14 6, .rstore 14 12])

def epsS : Stmt :=
  RAM.block [.rconst 12 (1 / 17592186044416), .rdiv 12 12 8, .rdiv 12 12 8, .rdiv 12 12 8,
    .rdiv 12 12 8, .nadd 11 6 6, .nadd 11 11 11, .nadd 11 11 1, .rstore 11 12]

def prepS : Stmt :=
  .seq decode (.seq lenS (.seq copyS (.seq mS (.seq nS epsS))))

/-- The host index registers set up by `prepS`. -/
structure HN (m n : ℕ) (N : ℕ → ℕ) : Prop where
  i0 : N 0 = 0
  i1 : N 1 = 1
  i2 : N 2 = m
  i3 : N 3 = n
  i5 : N 5 = n * n
  i6 : N 6 = ell m n
  i15 : N 15 = 101 + ell m n + (n + n * n)
  i16 : N 16 = n + n * n

lemma HN.congr {N N' : ℕ → ℕ} (h : HN m n N)
    (e : ∀ x, (x < 10 ∨ x = 15 ∨ x = 16) → N' x = N x) : HN m n N' := by
  obtain ⟨a, b, c, d, f, g, i, j⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e _ (by decide)] <;> assumption

lemma lenS_spec (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hm : m0.N 2 = m)
    (hn : m0.N 3 = n) :
    H lenS m0 (fun m' => HN m n m'.N ∧ m'.N 7 = ell m n - 2 ∧ m'.N 8 = ell m n - 1 ∧
      m'.R = m0.R ∧ ∀ x, 900 ≤ x → m'.N x = m0.N x) 0 := by
  have h1 := H_mulN (d := 4) (a := 2) (b := 3) (c := 40) m0 z o (by decide) (by decide)
  refine (H.seq (r2 := 0) h1 (fun m1 ⟨R1, v1, f1⟩ => ?_)).mono (fun _ h => h) (by decide)
  have z1 : m1.N 0 = 0 := by rw [f1 0 (by decide) (by decide), z]
  have o1 : m1.N 1 = 1 := by rw [f1 1 (by decide) (by decide), o]
  have h2 := H_mulN (d := 5) (a := 3) (b := 3) (c := 40) m1 z1 o1 (by decide) (by decide)
  refine (H.seq (r2 := 0) h2 (fun m2 ⟨R2, v2, f2⟩ => ?_)).mono (fun _ h => h) (by decide)
  have a0 : m2.N 0 = 0 := by rw [f2 0 (by decide) (by decide), z1]
  have a1 : m2.N 1 = 1 := by rw [f2 1 (by decide) (by decide), o1]
  have a2 : m2.N 2 = m := by
    rw [f2 2 (by decide) (by decide), f1 2 (by decide) (by decide), hm]
  have a3 : m2.N 3 = n := by
    rw [f2 3 (by decide) (by decide), f1 3 (by decide) (by decide), hn]
  have a4 : m2.N 4 = m * n := by rw [f2 4 (by decide) (by decide), v1, hm, hn]
  have a5 : m2.N 5 = n * n := by rw [v2, f1 3 (by decide) (by decide), hn]
  have hi : ∀ x, 900 ≤ x → m2.N x = m0.N x := fun x hx => by
    rw [f2 x (by omega) (by omega), f1 x (by omega) (by omega)]
  apply H.block
  have ag : Agrees [(0, 0), (1, 1), (2, m), (3, n), (4, m * n), (5, n * n)] m2.N :=
    ((((((Agrees.nil _).cons a5).cons a4).cons a3).cons a2).cons a1).cons a0
  obtain ⟨hR, hv, hf⟩ := nev_spec [.nadd 6 4 4, .nadd 6 6 3, .nadd 6 6 3, .nadd 6 6 2,
    .nadd 6 6 2, .nadd 6 6 1, .nadd 6 6 1, .nsub 7 6 1, .nsub 7 7 1, .nsub 8 6 1, .nadd 16 3 5,
    .nconst 15 101, .nadd 15 15 6, .nadd 15 15 16] _ _ m2 rfl ag
  have v0 := hv 0 _ rfl
  have v1' := hv 1 _ rfl
  have v2' := hv 2 _ rfl
  have v3 := hv 3 _ rfl
  have v5 := hv 5 _ rfl
  have v6 := hv 6 _ rfl
  have v7 := hv 7 _ rfl
  have v8 := hv 8 _ rfl
  have v15 := hv 15 _ rfl
  have v16 := hv 16 _ rfl
  refine ⟨⟨v0, v1', v2', v3, v5, ?_, ?_, v16⟩, ?_, ?_, by rw [hR, R2, R1], fun x hx => ?_⟩
  · rw [v6]; unfold ell; omega
  · rw [v15]; unfold ell; omega
  · rw [v7]; unfold ell; omega
  · rw [v8]; unfold ell; omega
  · rw [hf x (fun o ho => ?_), hi x hx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp only [dstN] <;> omega

/-- Cells holding the copies of the input cell `i`. -/
def Dst (i a : ℕ) : Prop := a = 4 * i + 1 ∨ a = 4 * i + 2 ∨ a = 4 * i + 403

lemma copyS_spec (L : ℕ) (hL : 2 ≤ L) (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1)
    (h7 : m0.N 7 = L - 2) (h8 : m0.N 8 = L - 1) :
    H copyS m0 (fun m' => (∀ i, 2 ≤ i → i < L → m'.R (4 * i + 1) = m0.R i ∧
        m'.R (4 * i + 2) = 0 ∧ m'.R (4 * i + 403) = m0.R i) ∧
      (∀ a, a ≠ 0 → (∀ i, 2 ≤ i → i < L → ¬ Dst i a) → m'.R a = m0.R a) ∧
      (∀ x, x < 30 → m'.N x = m0.N x)) 0 := by
  set J : ℕ → Mem → Prop := fun k m' => (∀ i, L - k ≤ i → i < L →
      m'.R (4 * i + 1) = m0.R i ∧ m'.R (4 * i + 2) = 0 ∧ m'.R (4 * i + 403) = m0.R i) ∧
    (∀ a, a ≠ 0 → (∀ i, L - k ≤ i → i < L → ¬ Dst i a) → m'.R a = m0.R a) ∧
    (∀ x, x < 30 → m'.N x = m0.N x) with hJ
  have main := H.for_ (c := 30) (bnd := 7) (K := L - 2) (body := copyBody) (J := J) (r := 0)
    (by decide) (by decide) m0 z o h7
    (fun k m' v ⟨a, b, c⟩ => ⟨a, b, fun x hx => by
      have : x ≠ 30 := by omega
      simp only [Mem.setN, Function.update_of_ne this]
      exact c x hx⟩)
    ⟨fun i hi hi2 => by omega, fun _ _ _ => rfl, fun _ _ => rfl⟩
    (fun k hk m1 ⟨J1, J2, J3⟩ hc hN => by
      set i := L - 1 - k with hi
      have i2 : 2 ≤ i := by omega
      have iL : i < L := by omega
      have e8 : m1.N 8 = L - 1 := by rw [J3 8 (by omega), h8]
      have e1 : m1.N 1 = 1 := by rw [J3 1 (by omega), o]
      have src : m1.R i = m0.R i := by
        refine J2 i (by omega) (fun i' h1 h2 hd => ?_)
        unfold Dst at hd; omega
      refine (H.block (Q := fun m2 => J (k + 1) m2 ∧ ∀ x ≤ 30, m2.N x = m1.N x) ?_).mono
        (fun _ h => h) (by simp [costs, Op.cost])
      set R' := Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update m1.R 0 (m1.R i)) (4 * i + 1) (m1.R i))
          (4 * i + 403) (m1.R i)) 0 0) (4 * i + 2) 0) 0 (((0 : ℚ) : ℝ)) with hR'
      have eff : (effs [.nsub 31 8 30, .nadd 32 31 31, .nadd 32 32 32, .rload 0 31, .nadd 33 32 1,
          .rstore 33 0, .nconst 34 403, .nadd 34 32 34, .rstore 34 0, .rconst 0 0,
          .nadd 35 33 1, .rstore 35 0] m1).R
            = Function.update (Function.update (Function.update (Function.update
              (Function.update m1.R 0 (m1.R i)) (4 * i + 1) (m1.R i)) (4 * i + 403) (m1.R i))
              0 0) (4 * i + 2) 0 ∧
          ∀ x, x ≤ 30 → (effs [.nsub 31 8 30, .nadd 32 31 31, .nadd 32 32 32,
            .rload 0 31, .nadd 33 32 1, .rstore 33 0, .nconst 34 403, .nadd 34 32 34,
            .rstore 34 0, .rconst 0 0, .nadd 35 33 1, .rstore 35 0] m1).N x = m1.N x := by
        have q1 : i + i + (i + i) = 4 * i := by omega
        have q2 : 4 * i + 1 + 1 = 4 * i + 2 := by omega
        constructor
        · simp (disch := omega) only [effs, List.foldl, Op.eff, Function.update_self,
            Function.update_of_ne, e8, e1, hc, ← hi, q1, q2, Rat.cast_zero]
        · intro x hx
          simp (disch := omega) only [effs, List.foldl, Op.eff, Function.update_of_ne]
      obtain ⟨eR, eN⟩ := eff
      have r1 : ∀ a, a ≠ 0 → ¬ Dst i a →
          (Function.update (Function.update (Function.update (Function.update
            (Function.update m1.R 0 (m1.R i)) (4 * i + 1) (m1.R i)) (4 * i + 403) (m1.R i))
            0 0) (4 * i + 2) 0) a = m1.R a := by
        intro a a0 hd
        unfold Dst at hd
        simp (disch := omega) only [Function.update_of_ne]
      refine ⟨⟨fun i' h1 h2 => ?_, fun a a0 hd => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
      · rw [eR]
        by_cases h : i' = i
        · subst h
          refine ⟨?_, ?_, ?_⟩ <;>
            simp (disch := omega) only [Function.update_self, Function.update_of_ne, src]
        · have old := J1 i' (by omega) h2
          refine ⟨?_, ?_, ?_⟩
          · rw [r1 _ (by omega) (by unfold Dst; omega)]; exact old.1
          · rw [r1 _ (by omega) (by unfold Dst; omega)]; exact old.2.1
          · rw [r1 _ (by omega) (by unfold Dst; omega)]; exact old.2.2
      · rw [eR, r1 a a0 (hd i (by omega) iL)]
        exact J2 a a0 (fun i' h1 h2 => hd i' (by omega) h2)
      · rw [eN x (by omega)]
        exact J3 x hx
      · rw [eN x (by omega)])
  refine main.mono (fun m' ⟨⟨a, b, c⟩, _⟩ => ⟨fun i h1 h2 => a i (by omega) h2,
    fun x x0 hx => b x x0 (fun i h1 h2 => hx i (by omega) h2), c⟩) (by simp)

/-- A loop adding `R[4]` to `R[r]`, `N[bnd]` times. -/
lemma count_spec (r bnd K : ℕ) (hb : bnd < 30) (hr : r ≠ 4) (m0 : Mem) (z : m0.N 0 = 0)
    (o : m0.N 1 = 1) (hK : m0.N bnd = K) (h4 : m0.R 4 = 1) (hr0 : m0.R r = 0) :
    H (forN 30 bnd (.op (.radd r r 4))) m0 (fun m' => m'.R r = K ∧
      (∀ a, a ≠ r → m'.R a = m0.R a) ∧ ∀ x < 30, m'.N x = m0.N x) K := by
  have main := H_forR (c := 30) (bnd := bnd) (K := K) (r := 1) (body := .op (.radd r r 4))
    (fun k R => R r = k ∧ ∀ a, a ≠ r → R a = m0.R a) (by decide) hb m0 z o hK
    ⟨by simpa using hr0, fun _ _ => rfl⟩
    (fun k hk m1 ⟨J1, J2⟩ hc hN => by
      refine ⟨_, _, _, Exec.op _ m1, le_rfl, ⟨?_, fun a ha => ?_⟩, fun x _ => rfl⟩
      · simp only [Op.eff, Function.update_self]
        rw [J1, J2 4 (Ne.symm hr), h4]; push_cast; ring
      · simp only [Op.eff, Function.update_of_ne ha]
        exact J2 a ha)
  exact main.mono (fun m' ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩) (by omega)

lemma mS_spec (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hm : m0.N 2 = m) :
    H mS m0 (fun m' => m'.R 4 = 1 ∧ m'.R 8 = 0 ∧ m'.R 1 = m ∧ m'.R 3 = m ∧ m'.R 403 = m ∧
      m'.R 2 = 0 ∧
      (∀ a, a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 8 → a ≠ 403 → m'.R a = m0.R a) ∧
      ∀ x, x < 12 ∨ x = 15 ∨ x = 16 → m'.N x = m0.N x) m := by
  have s1 : H (RAM.block [.rconst 4 1, .rconst 0 0]) m0 (fun m1 => m1.R 4 = 1 ∧ m1.R 0 = 0 ∧
      (∀ a, a ≠ 0 → a ≠ 4 → m1.R a = m0.R a) ∧ m1.N = m0.N) 0 := by
    refine (H.block (Q := fun m1 => m1.R 4 = 1 ∧ m1.R 0 = 0 ∧
      (∀ a, a ≠ 0 → a ≠ 4 → m1.R a = m0.R a) ∧ m1.N = m0.N) ?_).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, ?_, fun a a0 a4 => ?_, trivial⟩
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp (disch := omega) only [Function.update_of_ne]
  unfold mS
  refine (H.seq (r2 := m + 0) s1 (fun m1 ⟨a4, a0, F1, N1⟩ => ?_)).mono (fun _ h => h) (by omega)
  have s2 := count_spec 0 2 m (by decide) (by decide) m1 (by rw [N1, z]) (by rw [N1, o])
    (by rw [N1, hm]) a4 a0
  have s3 : ∀ m2 : Mem, m2.R 0 = m → H (RAM.block [.nconst 12 1, .rstore 12 0, .nconst 13 3,
      .rstore 13 0, .nconst 13 403, .rstore 13 0, .rconst 8 0, .nconst 14 2, .rstore 14 8]) m2
      (fun m3 => m3.R 8 = 0 ∧ m3.R 1 = m ∧ m3.R 3 = m ∧ m3.R 403 = m ∧ m3.R 2 = 0 ∧
        (∀ a, a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 8 → a ≠ 403 → m3.R a = m2.R a) ∧
        ∀ x, x < 12 ∨ x = 15 ∨ x = 16 → m3.N x = m2.N x) 0 := by
    intro m2 h0
    refine (H.block (Q := fun m3 => m3.R 8 = 0 ∧ m3.R 1 = m ∧ m3.R 3 = m ∧ m3.R 403 = m ∧
        m3.R 2 = 0 ∧ (∀ a, a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 8 → a ≠ 403 → m3.R a = m2.R a) ∧
        ∀ x, x < 12 ∨ x = 15 ∨ x = 16 → m3.N x = m2.N x) ?_).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun a b c d e f => ?_, fun x hx => ?_⟩
    · simp [Function.update_apply]
    · simp [Function.update_apply, h0]
    · simp [Function.update_apply, h0]
    · simp [Function.update_apply, h0]
    · simp [Function.update_apply]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · simp (disch := omega) only [Function.update_of_ne]
  refine H.seq s2 (fun m2 ⟨b0, F2, N2⟩ => ?_)
  refine (s3 m2 b0).mono (fun m3 ⟨c8, c1, c3, c403, c2, F3, N3⟩ => ⟨?_, c8, c1, c3, c403, c2,
    fun a x0 x1 x2 x3 x4 x8 x403 => ?_, fun x hx => ?_⟩) le_rfl
  · rw [F3 4 (by decide) (by decide) (by decide) (by decide) (by decide), F2 4 (by decide), a4]
  · rw [F3 a x1 x2 x3 x8 x403, F2 a x0, F1 a x0 x4]
  · rw [N3 x hx, N2 x (by omega), N1]

lemma nS_spec (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hn : m0.N 3 = n) (h4 : m0.R 4 = 1)
    (h8 : m0.R 8 = 0) :
    H nS m0 (fun m' => m'.R 8 = n ∧ m'.R 5 = n ∧ m'.R 7 = n ∧ m'.R 407 = n ∧ m'.R 6 = 0 ∧
      (∀ a, a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 8 → a ≠ 12 → a ≠ 407 → m'.R a = m0.R a) ∧
      ∀ x, x < 12 ∨ x = 15 ∨ x = 16 → m'.N x = m0.N x) n := by
  unfold nS
  have s2 := count_spec 8 3 n (by decide) (by decide) m0 z o hn h4 h8
  refine (H.seq (r2 := 0) s2 (fun m1 ⟨b8, F1, N1⟩ => ?_)).mono (fun _ h => h) (by omega)
  refine (H.block (Q := fun m2 => m2.R 8 = n ∧ m2.R 5 = n ∧ m2.R 7 = n ∧ m2.R 407 = n ∧
      m2.R 6 = 0 ∧ (∀ a, a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 12 → a ≠ 407 → m2.R a = m1.R a) ∧
      ∀ x, x < 12 ∨ x = 15 ∨ x = 16 → m2.N x = m1.N x) ?_).mono
    (fun m2 ⟨c8, c5, c7, c407, c6, F2, N2⟩ => ⟨c8, c5, c7, c407, c6,
      fun a x5 x6 x7 x8 x12 x407 => by rw [F2 a x5 x6 x7 x12 x407, F1 a x8],
      fun x hx => by rw [N2 x hx, N1 x (by omega)]⟩)
    (by simp [costs, Op.cost])
  simp only [effs, List.foldl, Op.eff]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a b c d e f => ?_, fun x hx => ?_⟩
  · simp [Function.update_apply, b8]
  · simp [Function.update_apply, b8]
  · simp [Function.update_apply, b8]
  · simp [Function.update_apply, b8]
  · simp [Function.update_apply]
  · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  · simp (disch := omega) only [Function.update_of_ne]

lemma epsS_spec (m0 : Mem) (L : ℕ) (o : m0.N 1 = 1) (h6 : m0.N 6 = L) (h8 : m0.R 8 = n) :
    H epsS m0 (fun m' => m'.R (4 * L + 1) = 1 / 17592186044416 / n / n / n / n ∧
      (∀ a, a ≠ 12 → a ≠ 4 * L + 1 → m'.R a = m0.R a) ∧
      ∀ x, x ≠ 11 → m'.N x = m0.N x) 4 := by
  refine (H.block (Q := fun m' => m'.R (4 * L + 1) = 1 / 17592186044416 / n / n / n / n ∧
      (∀ a, a ≠ 12 → a ≠ 4 * L + 1 → m'.R a = m0.R a) ∧
      ∀ x, x ≠ 11 → m'.N x = m0.N x) ?_).mono (fun _ h => h) (by simp [costs, Op.cost])
  have e : L + L + (L + L) = 4 * L := by omega
  have q : (((1 / 17592186044416 : ℚ)) : ℝ) = 1 / 17592186044416 := by norm_num
  simp only [effs, List.foldl, Op.eff]
  refine ⟨?_, fun a a1 a2 => ?_, fun x hx => ?_⟩
  · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h6, o, e, h8, q]
  · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h6, o, e]
  · simp (disch := omega) only [Function.update_of_ne]

/-! ### Index cells from `900` on are left alone by low programs -/

def opLo : Op → Bool
  | .nconst i _ => decide (i < 900)
  | .nadd i _ _ => decide (i < 900)
  | .nsub i _ _ => decide (i < 900)
  | .nload i _ => decide (i < 900)
  | .nstore _ _ => false
  | _ => true

def stmtLo : Stmt → Bool
  | .skip => true
  | .op o => opLo o
  | .seq a b => stmtLo a && stmtLo b
  | .ite _ a b => stmtLo a && stmtLo b
  | .loop _ b => stmtLo b

lemma op_hi (o : Op) (h : opLo o = true) (m0 : Mem) (x : ℕ) (hx : 900 ≤ x) :
    (o.eff m0).N x = m0.N x := by
  cases o <;> simp [opLo] at h <;> simp only [Op.eff] <;>
    exact Function.update_of_ne (by omega) _ _

lemma exec_hi {S : Stmt} {m0 m1 : Mem} {t r : ℕ} (h : Exec S m0 m1 t r) :
    stmtLo S = true → ∀ x, 900 ≤ x → m1.N x = m0.N x := by
  induction h with
  | skip m => intro _ x _; rfl
  | op o m => intro hS x hx; exact op_hi o hS m x hx
  | seq _ _ iha ihb =>
      intro hS x hx
      simp only [stmtLo, Bool.and_eq_true] at hS
      rw [ihb hS.2 x hx, iha hS.1 x hx]
  | iteT _ _ ih =>
      intro hS x hx
      simp only [stmtLo, Bool.and_eq_true] at hS
      exact ih hS.1 x hx
  | iteF _ _ _ ih =>
      intro hS x hx
      simp only [stmtLo, Bool.and_eq_true] at hS
      exact ih hS.2 x hx
  | loopF _ _ => intro _ x _; rfl
  | loopT _ _ _ _ ih1 ih2 =>
      intro hS x hx
      rw [ih2 hS x hx, ih1 hS x hx]

lemma H_hi {S : Stmt} {m0 : Mem} {Q : Mem → Prop} {r : ℕ} (hS : stmtLo S = true)
    (h : H S m0 Q r) : H S m0 (fun m' => Q m' ∧ ∀ x, 900 ≤ x → m'.N x = m0.N x) r := by
  obtain ⟨m', t, k, he, hk, hq⟩ := h
  exact ⟨m', t, k, he, hk, hq, exec_hi he hS⟩

/-! ### Fragments -/

lemma FH_ofH {S : Stmt} {m0 : Mem} {Q : Mem → Prop} {r : ℕ} (h : H S m0 Q r) :
    FH (Frag.ofStmt S) m0 Q r := by
  obtain ⟨m', t, k, he, hk, hq⟩ := h
  exact FH.ofExec he hk hq

lemma FH_sub {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) {S : Stmt} {v : Mem} {Q : Mem → Prop}
    {r : ℕ} (hS : H S v Q r) (h : Mem) (hs : Sim br cr h v.R v.N) (z : h.N 0 = 0)
    (o : h.N 1 = 1) :
    FH (reloc br cr (RAM.prog S)) h
      (fun h' => ∃ v', Q v' ∧ Sim br cr h' v'.R v'.N ∧ Fr br cr h h') r := by
  obtain ⟨v', t, k, he, hk, hq⟩ := hS
  have hc : CodeAt (RAM.prog S) 0 (compile S 0) := ⟨[], [Instr.halt], by simp [RAM.prog], rfl⟩
  have hrun := exec_run he 0 hc
  have hh : IsHalted (RAM.prog S) ⟨0 + S.size, v'.R, v'.N⟩ := by
    right
    simp [RAM.prog, compile_length]
  exact (FH_reloc hbr hcr (prog_admissible S) hrun hh h hs z o).mono
    (fun h' q => ⟨v', hq, q.1, q.2⟩) hk

/-! ### Copy loops -/

def copyL (bnd : ℕ) (aops : List Op) : Stmt :=
  forN 30 bnd (.seq (RAM.block aops) (RAM.block [.rload 0 32, .rstore 33 0]))

lemma copy_spec (bnd K : ℕ) (hb : bnd < 30) (aops : List Op) (hc0 : costs aops = 0)
    (src dst : ℕ → ℕ) (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hK : m0.N bnd = K)
    (ha : ∀ k < K, ∀ m1 : Mem, (∀ x < 30, m1.N x = m0.N x) → m1.N 30 = k →
      (effs aops m1).R = m1.R ∧ (effs aops m1).N 32 = src k ∧ (effs aops m1).N 33 = dst k ∧
      ∀ x ≤ 30, (effs aops m1).N x = m1.N x)
    (dinj : ∀ i < K, ∀ j < K, dst i = dst j → i = j)
    (h0 : ∀ k < K, src k ≠ 0 ∧ dst k ≠ 0)
    (hsd : ∀ k < K, ∀ i < k, src k ≠ dst i) :
    H (copyL bnd aops) m0 (fun m' => (∀ k < K, m'.R (dst k) = m0.R (src k)) ∧
      (∀ a, a ≠ 0 → (∀ k < K, a ≠ dst k) → m'.R a = m0.R a) ∧ ∀ x < 30, m'.N x = m0.N x) 0 := by
  have main := H.for_ (c := 30) (bnd := bnd) (K := K)
    (body := .seq (RAM.block aops) (RAM.block [.rload 0 32, .rstore 33 0]))
    (J := fun k m' => (∀ i < k, m'.R (dst i) = m0.R (src i)) ∧
      (∀ a, a ≠ 0 → (∀ i < k, a ≠ dst i) → m'.R a = m0.R a)) (r := 0)
    (by decide) hb m0 z o hK (fun _ _ _ h => h)
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk m1 ⟨J1, J2⟩ hc hN => by
      obtain ⟨eR, e32, e33, eN⟩ := ha k hk m1 hN hc
      have s1 : H (RAM.block aops) m1 (fun m2 => m2 = effs aops m1) 0 :=
        (H.block (Q := fun m2 => m2 = effs aops m1) rfl).mono (fun _ h => h) (by rw [hc0])
      refine (H.seq (r2 := 0) s1 (fun m2 e => ?_)).mono (fun _ h => h) (by omega)
      subst e
      refine (H.block (l := [.rload 0 32, .rstore 33 0]) (Q := fun m3 =>
        ((∀ i < k + 1, m3.R (dst i) = m0.R (src i)) ∧
          (∀ a, a ≠ 0 → (∀ i < k + 1, a ≠ dst i) → m3.R a = m0.R a)) ∧
        ∀ x ≤ 30, m3.N x = m1.N x) ?_).mono (fun _ h => h) (by simp [costs, Op.cost])
      have src0 : m1.R (src k) = m0.R (src k) := J2 _ (h0 k hk).1 (hsd k hk)
      have d0 := (h0 k hk).2
      simp only [effs, List.foldl, Op.eff] at eR e32 e33 eN ⊢
      rw [eR, e32, e33, Function.update_self, src0]
      refine ⟨⟨fun i hi => ?_, fun a a0 hd => ?_⟩, eN⟩
      · by_cases h : i = k
        · subst h; rw [Function.update_self]
        · have hik : i < k := by omega
          have n1 : dst i ≠ dst k := fun e => h (dinj i (by omega) k hk e)
          rw [Function.update_of_ne n1, Function.update_of_ne (h0 i (by omega)).2]
          exact J1 i hik
      · rw [Function.update_of_ne (hd k (by omega)), Function.update_of_ne a0]
        exact J2 a a0 (fun i hi => hd i (by omega)))
  exact main.mono (fun m' ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩) (by simp)

/-! ### Phase A -/

lemma getD_state (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (ε : ℝ) :
    (stateLayout A st).length = ell m n ∧
    (∀ i < ell m n, (stateLayout A st).getD i 0 = (inputL A st ε).getD i 0) ∧
    (∀ i, ell m n ≤ i → (stateLayout A st).getD i 0 = 0) ∧
    (inputL A st ε).getD (ell m n) 0 = ε ∧
    (∀ i, ell m n < i → (inputL A st ε).getD i 0 = 0) := by
  have l1 : (inputL A st ε).length = ell m n + 1 := by
    rw [length_inputL]; unfold ell; omega
  have l0 : (stateLayout A st).length = ell m n := by
    have : (inputL A st ε).length = (stateLayout A st).length + 1 := by simp [inputL]
    omega
  refine ⟨l0, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · exact (List.getD_append _ _ _ _ (by omega)).symm
  · exact List.getD_eq_default _ _ (by omega)
  · have e : ell m n = 2 + m * n + n + n + m * n + m + m := by unfold ell; omega
    rw [e]; exact in_eps A st ε
  · exact List.getD_eq_default _ _ (by omega)

/-- The state of the host after phase A. -/
structure Pre (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Mem) : Prop where
  hn : HN m n h.N
  r1 : ∀ i, h.R (4 * i + 1) = (inputL A st (epsA n)).getD i 0
  r2 : ∀ i, h.R (4 * i + 2) = 0
  r3 : ∀ i < ell m n, h.R (4 * i + 403) = (inputL A st (epsA n)).getD i 0
  h3 : h.R 3 = m
  h7 : h.R 7 = n
  hi : ∀ x, 900 ≤ x → h.N x = 0

lemma prep_spec (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hn : 17 ≤ n) :
    H prepS ⟨fun i => (stateLayout A st).getD i 0, fun _ => 0⟩ (Pre A st)
      (10 * (m + n) + 30 + (m + n + 4)) := by
  set m00 : Mem := ⟨fun i => (stateLayout A st).getD i 0, fun _ => 0⟩ with hm00
  obtain ⟨l0, gA, gB, gE, gF⟩ := getD_state A st (epsA n)
  have hL : 2 ≤ ell m n := by unfold ell; omega
  have g0 : (stateLayout A st).getD 0 0 = (m : ℝ) := by
    rw [gA 0 (by omega)]; exact in_m A st _
  have g1' : (stateLayout A st).getD 1 0 = (n : ℝ) := by
    rw [gA 1 (by omega)]; exact in_n A st _
  suffices h : H prepS m00 (fun h => HN m n h.N ∧
      (∀ i, h.R (4 * i + 1) = (inputL A st (epsA n)).getD i 0) ∧
      (∀ i, h.R (4 * i + 2) = 0) ∧
      (∀ i < ell m n, h.R (4 * i + 403) = (inputL A st (epsA n)).getD i 0) ∧
      h.R 3 = m ∧ h.R 7 = n) (10 * (m + n) + 30 + (m + n + 4)) by
    have h' := H_hi (S := prepS) (by rfl) h
    refine h'.mono (fun x ⟨⟨a, b, c, d, e, f⟩, g⟩ => ⟨a, b, c, d, e, f, fun y hy => ?_⟩) le_rfl
    rw [g y hy]
  unfold prepS
  have s1 := decode_spec m n (by omega) m00 g0 g1'
  refine (H.seq (r2 := 0 + (0 + (m + (n + 4)))) s1 (fun m1 ⟨z1, o1, a1, b1, F1⟩ => ?_)).mono
    (fun _ h => h) (by omega)
  have s2 := lenS_spec (m := m) (n := n) m1 z1 o1 a1 b1
  refine H.seq s2 (fun m2 ⟨hn2, e7, e8, R2, _⟩ => ?_)
  have s3 := copyS_spec (ell m n) hL m2 hn2.i0 hn2.i1 e7 e8
  refine H.seq s3 (fun m3 ⟨c3, F3, N3⟩ => ?_)
  have hn3 : HN m n m3.N := hn2.congr (fun x hx => N3 x (by omega))
  have s4 := mS_spec (m := m) m3 hn3.i0 hn3.i1 hn3.i2
  refine H.seq s4 (fun m4 ⟨d4, d8, d1, d3, d403, d2, F4, N4⟩ => ?_)
  have hn4 : HN m n m4.N := hn3.congr (fun x hx => N4 x (by omega))
  have s5 := nS_spec (n := n) m4 hn4.i0 hn4.i1 hn4.i3 d4 d8
  refine H.seq s5 (fun m5 ⟨e8', e5, e7', e407, e6, F5, N5⟩ => ?_)
  have hn5 : HN m n m5.N := hn4.congr (fun x hx => N5 x (by omega))
  have s6 := epsS_spec (n := n) m5 (ell m n) hn5.i1 hn5.i6 e8'
  refine s6.mono (fun m6 ⟨f1, F6, N6⟩ => ?_) le_rfl
  have hn6 : HN m n m6.N := hn5.congr (fun x hx => N6 x (by omega))
  have R20 : ∀ a, a ≠ 0 → a ≠ 1 → m2.R a = (stateLayout A st).getD a 0 := fun a x y => by
    rw [R2, F1 a x y]
  have late : ∀ a, a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 8 → a ≠ 12 →
      a ≠ 0 → a ≠ 403 → a ≠ 407 → a ≠ 4 * ell m n + 1 → m6.R a = m3.R a := by
    intro a p1 p2 p3 p4 p5 p6 p7 p8 p12 p0 p403 p407 pL
    rw [F6 a p12 pL, F5 a p5 p6 p7 p8 p12 p407, F4 a p0 p1 p2 p3 p4 p8 p403]
  have eps_eq : (1 / 17592186044416 / n / n / n / n : ℝ) = epsA n := by
    rw [(eps_facts hn).2.2.2.2]
    field_simp
  have c1 : m6.R 1 = m := by
    rw [F6 1 (by omega) (by omega), F5 1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), d1]
  have c2 : m6.R 2 = 0 := by
    rw [F6 2 (by omega) (by omega), F5 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), d2]
  have c3' : m6.R 3 = m := by
    rw [F6 3 (by omega) (by omega), F5 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), d3]
  have c403 : m6.R 403 = m := by
    rw [F6 403 (by omega) (by omega), F5 403 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), d403]
  have c5 : m6.R 5 = n := by rw [F6 5 (by omega) (by omega), e5]
  have c6 : m6.R 6 = 0 := by rw [F6 6 (by omega) (by omega), e6]
  have c7 : m6.R 7 = n := by rw [F6 7 (by omega) (by omega), e7']
  have c407 : m6.R 407 = n := by rw [F6 407 (by omega) (by omega), e407]
  refine ⟨hn6, fun i => ?_, fun i => ?_, fun i hi => ?_, c3', c7⟩
  · rcases Nat.lt_or_ge i 2 with h2 | h2
    · interval_cases i
      · rw [show 4 * 0 + 1 = 1 from rfl, c1, in_m]
      · rw [show 4 * 1 + 1 = 5 from rfl, c5, in_n]
    · rcases lt_trichotomy i (ell m n) with h | h | h
      · rw [late _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), (c3 i h2 h).1,
          R20 i (by omega) (by omega), gA i h]
      · subst h
        rw [f1, gE, eps_eq]
      · rw [late _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          F3 _ (by omega) (fun i' _ h' => by unfold Dst; omega), R20 _ (by omega) (by omega),
          gB _ (by omega), gF i h]
  · rcases Nat.lt_or_ge i 2 with h2 | h2
    · interval_cases i
      · exact c2
      · exact c6
    · rw [late _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rcases Nat.lt_or_ge i (ell m n) with h | h
      · exact (c3 i h2 h).2.1
      · rw [F3 _ (by omega) (fun i' _ h' => by unfold Dst; omega), R20 _ (by omega) (by omega),
          gB _ (by omega)]
  · rcases Nat.lt_or_ge i 2 with h2 | h2
    · interval_cases i
      · rw [show 4 * 0 + 403 = 403 from rfl, c403, in_m]
      · rw [show 4 * 1 + 403 = 407 from rfl, c407, in_n]
    · rw [late _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), (c3 i h2 hi).2.2,
        R20 i (by omega) (by omega), gA i hi]

lemma bg_eq (m n : ℕ) : bg m n = 101 + ell m n := by
  unfold bg br bc bT bV bx ell; omega

/-! ### Phase B: the black box `D.1` -/

def bOps : List Op :=
  [.nadd 31 6 30, .nadd 31 31 1, .nadd 31 31 31, .nadd 31 31 31, .nadd 32 31 1, .nconst 33 403,
    .nadd 33 31 33]

noncomputable def fragB (P1 : Program) : Frag :=
  Frag.guard 0 2 ((reloc 1 1000 P1).seq (Frag.ofStmt (copyL 16 bOps)))

/-- The state of the host after phase B. -/
structure Mid (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Mem) : Prop where
  hn : HN m n h.N
  z2 : ∀ i, h.N (3 * i + 1001) = 0
  z3 : ∀ i, h.N (3 * i + 1002) = 0
  r2 : ∀ i, h.R (4 * i + 2) = 0
  r3 : ∀ i < ell m n, h.R (4 * i + 403) = (inputL A st (epsA n)).getD i 0
  h3 : h.R 3 = m
  h7 : h.R 7 = n
  hD : m ≠ 0 → Approx A st (fun j => h.R (4 * (bg m n + j) + 3))
    (Matrix.of fun j k : Fin n => h.R (4 * (bH m n + j * n + k) + 3))

/-- What `D.1` delivers for this state. -/
def D1Run (P1 : Program) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (B1 : ℕ) : Prop :=
  1 ≤ m → ∃ t : ℕ,
    HaltsAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t ∧
    realOps P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t ≤ B1 ∧
    Approx A st (outputAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t n)
      (outputMatAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t n n n)

lemma fragB_spec {P1 : Program} (hP1 : Admissible P1) (A : Matrix (Fin m) (Fin n) ℝ)
    (st : St m n) {B1 : ℕ} (h1 : D1Run P1 A st B1) (h : Mem) (hp : Pre A st h) :
    FH (fragB P1) h (Mid A st) B1 := by
  have z : h.N 0 = 0 := hp.hn.i0
  have o : h.N 1 = 1 := hp.hn.i1
  refine FH.guard (fun hm => ?_) (fun hm => ?_)
  swap
  · rw [hp.hn.i0, hp.hn.i2] at hm
    refine ⟨⟨hp.hn, fun i => hp.hi _ (by omega), fun i => hp.hi _ (by omega), hp.r2, hp.r3,
      hp.h3, hp.h7, fun h' => absurd (Nat.pos_of_ne_zero h') hm⟩, by omega⟩
  rw [hp.hn.i0, hp.hn.i2] at hm
  obtain ⟨t, ht, hr, happ⟩ := h1 hm
  have bb := FH_reloc_halts (br := 1) (cr := 1000) (by decide) (by decide) hP1 ht hr h hp.r1
    (fun i => hp.hi _ (by omega)) z o
  refine (FH.seq (r2 := 0) bb (fun h' ⟨R1, F⟩ => ?_)).mono (fun _ h => h) (by omega)
  set S := (stateAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t).R with hS
  have fN : ∀ x < 900, h'.N x = h.N x := fun x hx =>
    F.N x (by omega) (by omega) (fun i => by omega)
  have hn' : HN m n h'.N := hp.hn.congr (fun x hx => fN x (by omega))
  have bge := bg_eq m n
  have s := copy_spec 16 (n + n * n) (by decide) bOps (by decide)
    (fun k => 4 * (ell m n + 1 + k) + 1) (fun k => 4 * (bg m n + k) + 3) h' hn'.i0 hn'.i1 hn'.i16
    (fun k hk m1 hN hc => by
      have a6 : m1.N 6 = ell m n := by rw [hN 6 (by omega), hn'.i6]
      have a1 : m1.N 1 = 1 := by rw [hN 1 (by omega), hn'.i1]
      have ag : Agrees [(1, 1), (6, ell m n), (30, k)] m1.N :=
        (((Agrees.nil _).cons hc).cons a6).cons a1
      obtain ⟨hR, hv, hf⟩ := nev_spec bOps _ _ m1 rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33]; omega, fun x hx => hf x (fun o ho => ?_)⟩
      simp only [bOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h <;> subst h <;> simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  refine FH_ofH ((H_hi (by rfl) s).mono (fun h'' ⟨⟨c1, c2, c3⟩, c4⟩ => ?_) le_rfl)
  have keep : ∀ a, a % 4 ≠ 1 → a ≠ 0 → (∀ k, a ≠ 4 * (bg m n + k) + 3) → h''.R a = h.R a :=
    fun a x y w => by rw [c2 a y (fun k _ => w k), F.R a x]
  have eG : ∀ k < n + n * n, h''.R (4 * (bg m n + k) + 3) = S (ell m n + 1 + k) := fun k hk => by
    rw [c1 k hk, R1]
  have len : (inputL A st (epsA n)).length = ell m n + 1 := by
    rw [length_inputL]; unfold ell; omega
  refine ⟨hn'.congr (fun x hx => c3 x (by omega)), fun i => ?_, fun i => ?_, fun i => ?_,
    fun i hi => ?_, ?_, ?_, fun _ => ?_⟩
  · rw [c4 _ (by omega), F.N _ (by omega) (by omega) (fun j => by omega), hp.hi _ (by omega)]
  · rw [c4 _ (by omega), F.N _ (by omega) (by omega) (fun j => by omega), hp.hi _ (by omega)]
  · rw [keep _ (by omega) (by omega) (fun k => by omega), hp.r2]
  · rw [keep _ (by omega) (by omega) (fun k => by omega), hp.r3 i hi]
  · rw [keep _ (by omega) (by omega) (fun k => by omega), hp.h3]
  · rw [keep _ (by omega) (by omega) (fun k => by omega), hp.h7]
  · have eg : (fun j : Fin n => h''.R (4 * (bg m n + j) + 3))
        = outputAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t n := by
      funext j
      have hj := j.isLt
      rw [eG j (by omega)]
      unfold outputAt
      rw [len, hS]
    have eH : (Matrix.of fun j k : Fin n => h''.R (4 * (bH m n + j * n + k) + 3))
        = outputMatAt P1 (inputL A st (epsA n)) (fun _ => (0, 0)) t n n n := by
      funext j k
      have hjk := cell_lt'' j.isLt k.isLt
      have e : bH m n + j * n + k = bg m n + (n + (j * n + k)) := by
        unfold bH; omega
      show h''.R _ = _
      rw [e, eG _ (by omega)]
      unfold outputMatAt
      rw [len, hS]
      congr 1
      omega
    rw [eg, eH]
    exact happ

/-! ### Phase D: the projector and `Q` -/

/-- The state of the host after phase D. -/
structure GM (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Mem) (v : Mem)
    (g : Fin n → ℝ) (Hm : Matrix (Fin n) (Fin n) ℝ) : Prop where
  hn : HN m n h.N
  z2 : ∀ i, h.N (3 * i + 1001) = 0
  r2 : ∀ i, h.R (4 * i + 2) = 0
  sim : Sim 3 1002 h v.R v.N
  idx : Idx m n v.N
  c10 : v.R 10 = 0
  c11 : v.R 11 = 1
  c17 : v.R 17 = 2
  app : Approx A st g Hm
  hP : ∀ j l : Fin n, v.R (bP m n + j * n + l) = Pmat A st g j l
  hQ : ∀ j l : Fin n, v.R (bQ m n + j * n + l) = Qm A st g Hm j l

/-! ### Phase E: the input of `D.2` -/

def eOps : List Op :=
  [.nadd 31 15 30, .nadd 31 31 31, .nadd 31 31 31, .nconst 32 3, .nadd 32 31 32, .nadd 31 30 30,
    .nadd 31 31 31, .nconst 33 6, .nadd 33 31 33]

def phaseE : Stmt :=
  .seq (RAM.block [.rconst 0 0, .rconst 4 1])
    (.seq (forN 30 3 (.op (.radd 0 0 4)))
      (.seq (RAM.block [.nconst 31 2, .rstore 31 0]) (copyL 5 eOps)))

lemma getD_mat_oob {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (k : ℕ) (hk : a * b ≤ k) :
    (matToList M).getD k 0 = 0 :=
  List.getD_eq_default _ _ (by rw [length_matToList]; exact hk)

lemma phaseE_spec (Q : Matrix (Fin n) (Fin n) ℝ) (h : Mem) (hN : HN m n h.N)
    (hn : 1 ≤ n) (r2 : ∀ i, h.R (4 * i + 2) = 0)
    (hQ : ∀ j l : Fin n, h.R (4 * (bQ m n + j * n + l) + 3) = Q j l) :
    H phaseE h (fun h' => (∀ i, h'.R (4 * i + 2) = ([(n : ℝ)] ++ matToList Q).getD i 0) ∧
      (∀ i, h'.R (4 * i + 3) = h.R (4 * i + 3)) ∧ HN m n h'.N ∧
      ∀ x, 900 ≤ x → h'.N x = h.N x) n := by
  suffices s : H phaseE h (fun h' =>
      (∀ i, h'.R (4 * i + 2) = ([(n : ℝ)] ++ matToList Q).getD i 0) ∧
      (∀ i, h'.R (4 * i + 3) = h.R (4 * i + 3)) ∧ HN m n h'.N) n by
    exact (H_hi (by rfl) s).mono (fun _ ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩) le_rfl
  unfold phaseE
  have s1 : H (RAM.block [.rconst 0 0, .rconst 4 1]) h (fun m1 => m1.R 4 = 1 ∧ m1.R 0 = 0 ∧
      (∀ a, a ≠ 0 → a ≠ 4 → m1.R a = h.R a) ∧ m1.N = h.N) 0 := by
    refine (H.block (Q := fun m1 => m1.R 4 = 1 ∧ m1.R 0 = 0 ∧
      (∀ a, a ≠ 0 → a ≠ 4 → m1.R a = h.R a) ∧ m1.N = h.N) ?_).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, ?_, fun a a0 a4 => ?_, trivial⟩
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp (disch := omega) only [Function.update_of_ne]
  refine (H.seq (r2 := n + (0 + 0)) s1 (fun m1 ⟨a4, a0, F1, N1⟩ => ?_)).mono (fun _ h => h)
    (by omega)
  have s2 := count_spec 0 3 n (by decide) (by decide) m1 (by rw [N1, hN.i0])
    (by rw [N1, hN.i1]) (by rw [N1, hN.i3]) a4 a0
  refine H.seq s2 (fun m2 ⟨b0, F2, N2⟩ => ?_)
  have hn2 : HN m n m2.N := hN.congr (fun x hx => by rw [N2 x (by omega), N1])
  have s3 : H (RAM.block [.nconst 31 2, .rstore 31 0]) m2 (fun m3 => m3.R 2 = n ∧
      (∀ a, a ≠ 2 → m3.R a = m2.R a) ∧ ∀ x < 30, m3.N x = m2.N x) 0 := by
    refine (H.block (Q := fun m3 => m3.R 2 = n ∧
      (∀ a, a ≠ 2 → m3.R a = m2.R a) ∧ ∀ x < 30, m3.N x = m2.N x) ?_).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, fun a a2 => ?_, fun x hx => ?_⟩
    · simp [Function.update_apply, b0]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · simp (disch := omega) only [Function.update_of_ne]
  refine H.seq s3 (fun m3 ⟨c2, F3, N3⟩ => ?_)
  have hn3 : HN m n m3.N := hn2.congr (fun x hx => N3 x (by omega))
  have keep3 : ∀ a, a ≠ 0 → a ≠ 4 → a ≠ 2 → m3.R a = h.R a := fun a x y w => by
    rw [F3 a w, F2 a x, F1 a x y]
  have s4 := copy_spec 5 (n * n) (by decide) eOps (by decide)
    (fun k => 4 * (bQ m n + k) + 3) (fun k => 4 * (1 + k) + 2) m3 hn3.i0 hn3.i1 hn3.i5
    (fun k hk x hx hc => by
      have a15 : x.N 15 = bQ m n := by
        rw [hx 15 (by omega), hn3.i15]
        unfold bQ bH; rw [bg_eq]; omega
      have a3 : x.N 3 = n := by rw [hx 3 (by omega), hn3.i3]
      have ag : Agrees [(15, bQ m n), (30, k)] x.N := ((Agrees.nil _).cons hc).cons a15
      obtain ⟨hR, hv, hf⟩ := nev_spec eOps _ _ x rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33]; omega, fun y hy => hf y (fun o ho => ?_)⟩
      simp only [eOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  refine s4.mono (fun m4 ⟨d1, d2, N4⟩ => ?_) le_rfl
  refine ⟨fun i => ?_, fun i => ?_, hn3.congr (fun x hx => N4 x (by omega))⟩
  · rcases i with _ | k
    · rw [show 4 * 0 + 2 = 2 from rfl, d2 2 (by omega) (fun k _ => by omega), c2]
      simp
    · have e : ([(n : ℝ)] ++ matToList Q).getD (k + 1) 0 = (matToList Q).getD k 0 := by simp
      rw [e]
      rcases Nat.lt_or_ge k (n * n) with hk | hk
      · have eq1 : 4 * (k + 1) + 2 = 4 * (1 + k) + 2 := by omega
        rw [eq1, d1 k hk, keep3 _ (by omega) (by omega) (by omega)]
        have hdiv : k / n < n := Nat.div_lt_of_lt_mul hk
        have hmod : k % n < n := Nat.mod_lt _ (by omega)
        have ek : k = k / n * n + k % n := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod k n).symm
        have q := hQ ⟨k / n, hdiv⟩ ⟨k % n, hmod⟩
        have g := get_mat Q ⟨k / n, hdiv⟩ ⟨k % n, hmod⟩
        simp only [Fin.val_mk] at q g
        rw [← ek] at g
        rw [add_assoc, ← ek] at q
        rw [q, g]
      · rw [getD_mat_oob Q k hk, d2 _ (by omega) (fun j hj => by omega),
          keep3 _ (by omega) (by omega) (by omega), r2]
  · rw [d2 _ (by omega) (fun k _ => by omega), keep3 _ (by omega) (by omega) (by omega)]

/-! ### Phases G and I -/

def gOps : List Op :=
  [.nadd 31 5 30, .nadd 31 31 1, .nadd 31 31 31, .nadd 31 31 31, .nconst 32 2, .nadd 32 31 32,
    .nadd 31 15 5, .nadd 31 31 30, .nadd 31 31 31, .nadd 31 31 31, .nconst 33 3, .nadd 33 31 33]

def iOps : List Op :=
  [.nadd 31 15 5, .nadd 31 31 3, .nadd 31 31 30, .nadd 31 31 31, .nadd 31 31 31, .nconst 32 3,
    .nadd 32 31 32, .nadd 33 6 30]

lemma phaseG_spec (h : Mem) (hN : HN m n h.N) :
    H (copyL 3 gOps) h (fun h' =>
      (∀ l < n, h'.R (4 * (bz m n + l) + 3) = h.R (4 * (1 + n * n + l) + 2)) ∧
      (∀ i, (∀ l < n, i ≠ bz m n + l) → h'.R (4 * i + 3) = h.R (4 * i + 3)) ∧
      HN m n h'.N ∧ ∀ x, 900 ≤ x → h'.N x = h.N x) 0 := by
  have bze : bz m n = 101 + ell m n + (n + n * n) + n * n := by
    unfold bz bQ bH; rw [bg_eq]; omega
  have s := copy_spec 3 n (by decide) gOps (by decide)
    (fun k => 4 * (1 + n * n + k) + 2) (fun k => 4 * (bz m n + k) + 3) h hN.i0 hN.i1 hN.i3
    (fun k hk x hx hc => by
      have a15 : x.N 15 = 101 + ell m n + (n + n * n) := by rw [hx 15 (by omega), hN.i15]
      have a5 : x.N 5 = n * n := by rw [hx 5 (by omega), hN.i5]
      have a1 : x.N 1 = 1 := by rw [hx 1 (by omega), hN.i1]
      have ag : Agrees [(1, 1), (5, n * n), (15, 101 + ell m n + (n + n * n)), (30, k)] x.N :=
        ((((Agrees.nil _).cons hc).cons a15).cons a5).cons a1
      obtain ⟨hR, hv, hf⟩ := nev_spec gOps _ _ x rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33]; omega, fun y hy => hf y (fun o ho => ?_)⟩
      simp only [gOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
        simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  refine (H_hi (by rfl) s).mono (fun h' ⟨⟨c1, c2, c3⟩, c4⟩ => ?_) le_rfl
  refine ⟨c1, fun i hi => ?_, hN.congr (fun x hx => c3 x (by omega)), c4⟩
  exact c2 _ (by omega) (fun k hk => by have := hi k hk; omega)

lemma phaseI_spec (h : Mem) (hN : HN m n h.N) :
    H (copyL 3 iOps) h (fun h' => ∀ l < n, h'.R (ell m n + l) = h.R (4 * (bh m n + l) + 3)) 0 := by
  have bhe : bh m n = 101 + ell m n + (n + n * n) + n * n + n := by
    unfold bh bz bQ bH; rw [bg_eq]; omega
  have hL : 2 ≤ ell m n := by unfold ell; omega
  have hLn : n ≤ ell m n := by unfold ell; omega
  have s := copy_spec 3 n (by decide) iOps (by decide)
    (fun k => 4 * (bh m n + k) + 3) (fun k => ell m n + k) h hN.i0 hN.i1 hN.i3
    (fun k hk x hx hc => by
      have a15 : x.N 15 = 101 + ell m n + (n + n * n) := by rw [hx 15 (by omega), hN.i15]
      have a5 : x.N 5 = n * n := by rw [hx 5 (by omega), hN.i5]
      have a3 : x.N 3 = n := by rw [hx 3 (by omega), hN.i3]
      have a6 : x.N 6 = ell m n := by rw [hx 6 (by omega), hN.i6]
      have ag : Agrees [(3, n), (5, n * n), (6, ell m n), (15, 101 + ell m n + (n + n * n)),
          (30, k)] x.N := (((((Agrees.nil _).cons hc).cons a15).cons a6).cons a5).cons a3
      obtain ⟨hR, hv, hf⟩ := nev_spec iOps _ _ x rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33], fun y hy => hf y (fun o ho => ?_)⟩
      simp only [iOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h | h <;> subst h <;> simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  exact s.mono (fun h' ⟨c1, _, _⟩ => c1) le_rfl

/-! ### The whole program -/

/-- What `D.2` delivers. -/
def D2Run (P2 : Program) (n R2 : ℕ) : Prop :=
  ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsSymm →
    (∃ μ : ℝ, μ < 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' Q) μ) →
    ∃ t : ℕ, HaltsAt P2 ([(n : ℝ)] ++ matToList Q) (fun _ => (0, 0)) t ∧
      realOps P2 ([(n : ℝ)] ++ matToList Q) (fun _ => (0, 0)) t ≤ R2 ∧
      outputAt P2 ([(n : ℝ)] ++ matToList Q) (fun _ => (0, 0)) t n ⬝ᵥ
        (Q *ᵥ outputAt P2 ([(n : ℝ)] ++ matToList Q) (fun _ => (0, 0)) t n) < 0

/-! ### Cost bounds -/

end VecBalPoly.Dev.L21

namespace VecBalPoly

end VecBalPoly
end

section
set_option autoImplicit false
set_option linter.all false

/-! The cleanup of Algorithm 2.2 as a structured program on the listing of a state. -/

namespace VecBalPoly.Dev.P23

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P VecBalPoly.Dev.L21 MatMulTimeLP Finset

open Classical
attribute [local irreducible] Ad.val

variable {m n : ℕ}

/-- The constants. -/
structure Cst (R : ℕ → ℝ) : Prop where
  c0 : R 10 = 0
  c1 : R 11 = 1
  cm : R 12 = -1
  c256 : R 13 = 256
  c16 : R 14 = 16

lemma Cst.congr {R R' : ℕ → ℝ} (h : Cst R) (e : ∀ a, 10 ≤ a → a < 15 → R' a = R a) : Cst R' := by
  obtain ⟨a, b, c, d, f⟩ := h
  constructor <;> rw [e _ (by decide) (by decide)] <;> assumption

/-- The index registers, the constants. -/
structure Base2 (m n : ℕ) (s : Mem) : Prop where
  idx : Idx m n s.N
  cst : Cst s.R

lemma Base2.congr {s s' : Mem} (h : Base2 m n s) (eN : ∀ x < 30, s'.N x = s.N x)
    (eR : ∀ a, 10 ≤ a → a < 15 → s'.R a = s.R a) : Base2 m n s' :=
  ⟨h.idx.congr eN, h.cst.congr eR⟩

def ind {α : Type*} [DecidableEq α] (S : Finset α) (j : α) : ℝ := if j ∈ S then 1 else 0

/-! ### Addresses -/

lemma ad_vec (N : ℕ → ℕ) (b j B J : ℕ) (h0 : N 0 = 0) (hb : N b = B) (hj : N j = J) :
    Ad.val ⟨b, 0, 0, j⟩ N = B + J := by
  unfold Ad.val; simp [h0, hb, hj]

lemma ad_mat (N : ℕ → ℕ) (b i j B I J : ℕ) (hw : N 3 = n) (hb : N b = B) (hi : N i = I)
    (hj : N j = J) : Ad.val ⟨b, i, 3, j⟩ N = B + I * n + J := by
  unfold Ad.val; simp [hw, hb, hi, hj]

/-- Layout facts used to separate cells. -/
lemma lay (m n : ℕ) : bx m n = 102 + m * n ∧ bV m n = bx m n + n ∧ bT m n = bV m n + n ∧
    bc m n = bT m n + m * n ∧ br m n = bc m n + m ∧ bg m n = br m n + m + 1 ∧
    bH m n = bg m n + n := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma cA (i : Fin m) (j : Fin n) : 102 + i.val * n + j.val < bx m n := by
  have := cell_lt' i.isLt j.isLt
  unfold bx; omega

lemma cT (i : Fin m) (j : Fin n) : bT m n + i.val * n + j.val < bc m n := by
  have := cell_lt' i.isLt j.isLt
  unfold bc; omega

/-! ### The squared mass of a row -/

def qL : List RI :=
  [.load 31 ⟨13, 30, 3, 52⟩, .load 32 ⟨10, 30, 3, 52⟩, .mul 33 32 32, .mul 34 31 33, .add 30 30 34]

def qS : Stmt := .seq (code [.const 30 0]) (forN 52 3 (code qL))

lemma qS_spec (i : Fin m) (A : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin n)) (s : Mem)
    (hB : Base2 m n s) (c30 : s.N 30 = i)
    (hA : ∀ j : Fin n, s.R (102 + i * n + j) = A i j)
    (hT : ∀ j : Fin n, s.R (bT m n + i * n + j) = ind T j) :
    H qS s (fun s' => s'.R 30 = ∑ j ∈ T, A i j ^ 2 ∧
      (∀ a, ¬ (30 ≤ a ∧ a < 35) → s'.R a = s.R a) ∧ ∀ x ≤ 31, s'.N x = s.N x) (n * 3) := by
  have s1 : H (code [.const 30 0]) s (fun s' => s'.R 30 = 0 ∧ (∀ a, a ≠ 30 → s'.R a = s.R a) ∧
      ∀ x < 100, s'.N x = s.N x) 0 :=
    L21.const30 s hB.idx.i0 hB.idx.i1
  unfold qS
  refine (H.seq (r2 := n * 3) s1 (fun s1' ⟨z, F1, N1⟩ => ?_)).mono (fun _ h => h) (by omega)
  have h0 : s1'.N 0 = 0 := by rw [N1 0 (by decide), hB.idx.i0]
  have h1 : s1'.N 1 = 1 := by rw [N1 1 (by decide), hB.idx.i1]
  have h3 : s1'.N 3 = n := by rw [N1 3 (by decide), hB.idx.i3]
  set f : ℕ → ℝ := fun j => if h : j < n then ind T ⟨j, h⟩ * (A i ⟨j, h⟩ * A i ⟨j, h⟩) else 0
    with hf
  have main := H_forR (c := 52) (bnd := 3) (K := n) (r := 3) (body := code qL)
    (fun k R => R 30 = ∑ j ∈ range k, f j ∧ ∀ a, ¬ (30 ≤ a ∧ a < 35) → R a = s.R a)
    (by decide) (by decide) s1' h0 h1 h3
    ⟨by simpa using z, fun a ha => F1 a (by omega)⟩
    (fun k hk x ⟨J1, J2⟩ hc hN => by
      have eT : Ad.val ⟨13, 30, 3, 52⟩ x.N = bT m n + i * n + k :=
        ad_mat _ _ _ _ _ _ _ (by rw [hN 3 (by decide), h3])
          (by rw [hN 13 (by decide), N1 13 (by decide), hB.idx.i13])
          (by rw [hN 30 (by decide), N1 30 (by decide), c30]) hc
      have eA : Ad.val ⟨10, 30, 3, 52⟩ x.N = 102 + i * n + k :=
        ad_mat _ _ _ _ _ _ _ (by rw [hN 3 (by decide), h3])
          (by rw [hN 10 (by decide), N1 10 (by decide), hB.idx.i10])
          (by rw [hN 30 (by decide), N1 30 (by decide), c30]) hc
      have b1 := cA i ⟨k, hk⟩
      have b2 := cT i ⟨k, hk⟩
      have bs := bases m n
      simp only at b1 b2
      have g1 : 102 ≤ bT m n := by omega
      have vA : x.R (102 + i * n + k) = A i ⟨k, hk⟩ := by
        rw [J2 _ (by omega)]; exact hA ⟨k, hk⟩
      have vT : x.R (bT m n + i * n + k) = ind T ⟨k, hk⟩ := by
        rw [J2 _ (by omega)]; exact hT ⟨k, hk⟩
      refine H_codeK (c := 52) (by simp [qL, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), h0])
        (by rw [hN 1 (by decide), h1]) (by simp [qL, cost, RI.cost]) (by decide)
        (fun x' R' N' => ⟨?_, fun y hy => N' y (by omega)⟩)
      have n31 : 102 + i * n + k ≠ 31 := by omega
      have R'' : x'.R = Function.update (Function.update (Function.update (Function.update
          (Function.update x.R 31 (ind T ⟨k, hk⟩)) 32 (A i ⟨k, hk⟩)) 33
          (A i ⟨k, hk⟩ * A i ⟨k, hk⟩)) 34 (ind T ⟨k, hk⟩ * (A i ⟨k, hk⟩ * A i ⟨k, hk⟩))) 30
          (x.R 30 + ind T ⟨k, hk⟩ * (A i ⟨k, hk⟩ * A i ⟨k, hk⟩)) := by
        rw [R']
        simp only [run, qL, List.foldl, RI.sem, eT, eA, vT, Function.update_of_ne n31, vA,
          Function.update_self, Function.update_of_ne (show (31 : ℕ) ≠ 32 by decide),
          Function.update_of_ne (show (31 : ℕ) ≠ 33 by decide),
          Function.update_of_ne (show (30 : ℕ) ≠ 34 by decide),
          Function.update_of_ne (show (30 : ℕ) ≠ 33 by decide),
          Function.update_of_ne (show (30 : ℕ) ≠ 32 by decide),
          Function.update_of_ne (show (30 : ℕ) ≠ 31 by decide)]
      refine ⟨?_, fun a ha => ?_⟩
      · rw [R'', Function.update_self, J1, sum_range_succ, hf]
        simp only [dif_pos hk]
      · rw [R'']
        simp (disch := omega) only [Function.update_of_ne]
        exact J2 a ha)
  refine main.mono (fun s2 ⟨⟨v, F⟩, N2⟩ => ⟨?_, F, fun x hx => ?_⟩) le_rfl
  · rw [v, ← Fin.sum_univ_eq_sum_range f n]
    have e : ∀ j : Fin n, f j = if j ∈ T then A i j ^ 2 else 0 := fun j => by
      simp only [hf, dif_pos j.isLt, Fin.eta, ind]
      split_ifs <;> ring
    rw [sum_congr rfl (fun j _ => e j), sum_ite_mem, univ_inter]
  · rw [N2 x (by omega), N1 x (by omega)]

/-! ### One row: the data -/

/-- The retained set and the offset of row `i` in memory. -/
def TC (i : Fin m) (R : ℕ → ℝ) (T : Finset (Fin n)) (c : ℝ) : Prop :=
  (∀ j : Fin n, R (bT m n + i * n + j) = ind T j) ∧ R (bc m n + i) = c

/-- The cells which a row reads and never writes. -/
structure RowIn (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) (R : ℕ → ℝ) : Prop where
  a : ∀ j : Fin n, R (102 + i * n + j) = A i j
  x : ∀ j : Fin n, R (bx m n + j) = x j

/-- Host cells outside the registers and row `i`'s writable cells are unchanged. -/
def RowFr (m n : ℕ) (i : Fin m) (R R' : ℕ → ℝ) : Prop :=
  ∀ a, ¬ Reg a → (∀ j : Fin n, a ≠ bT m n + i * n + j) → a ≠ bc m n + i → R' a = R a

lemma RowFr.refl (i : Fin m) (R : ℕ → ℝ) : RowFr m n i R R := fun _ _ _ _ => rfl

lemma RowFr.trans {i : Fin m} {R R' R'' : ℕ → ℝ} (h : RowFr m n i R R') (h' : RowFr m n i R' R'') :
    RowFr m n i R R'' := fun a p q r => by rw [h' a p q r, h a p q r]

lemma RowFr.ofReg {i : Fin m} {R R' : ℕ → ℝ} (h : ∀ a, ¬ Reg a → R' a = R a) : RowFr m n i R R' :=
  fun a p _ _ => h a p

lemma RowIn.congr {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} {i : Fin m} {R R' : ℕ → ℝ}
    (h : RowIn A x i R) (e : RowFr m n i R R') : RowIn A x i R' := by
  have bs := bases m n
  have l := lay m n
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have b := cA i j
    rw [e _ (by unfold Reg; omega) (fun k => by omega) (by omega), h.a]
  · have b := j.isLt
    have := i.isLt
    rw [e _ (by unfold Reg; omega) (fun k => by omega) (by omega), h.x]

lemma TC.congr {i : Fin m} {R R' : ℕ → ℝ} {T : Finset (Fin n)} {c : ℝ} (h : TC i R T c)
    (e : ∀ a, ¬ Reg a → R' a = R a) : TC i R' T c := by
  have bs := bases m n
  refine ⟨fun j => ?_, ?_⟩
  · rw [e _ (by unfold Reg; omega), h.1]
  · rw [e _ (by unfold Reg; omega), h.2]

lemma H_op {o : Op} {s : Mem} {Q : Mem → Prop} {r : ℕ} (hc : o.cost ≤ r) (h : Q (o.eff s)) :
    H (.op o) s Q r :=
  ⟨_, _, _, Exec.op o s, hc, h⟩

/-- An `if` without `else`. -/
lemma H_when {c : Cond} {a : Stmt} {s : Mem} {Q : Mem → Prop} {r : ℕ} (h01 : s.N 0 < s.N 1)
    (ht : c.holds s → H a s Q r) (hf : ¬ c.holds s → Q s) :
    H (.ite c a .skip) s Q (r + c.cost) :=
  H.ite ht (fun h => H.skip ⟨hf h, h01⟩)

/-! ### Freezing -/

def frzL : List RI :=
  [.load 31 ⟨17, 0, 0, 52⟩, .load 32 ⟨13, 30, 3, 52⟩, .load 33 ⟨10, 30, 3, 52⟩,
    .load 34 ⟨11, 0, 0, 52⟩, .load 35 ⟨14, 0, 0, 30⟩, .mul 36 31 32, .mul 37 33 34,
    .mul 38 36 37, .add 39 35 38, .store ⟨14, 0, 0, 30⟩ 39, .sub 39 32 36,
    .store ⟨13, 30, 3, 52⟩ 39]

def frzS : Stmt := forN 52 3 (code frzL)

lemma run_frz (N : ℕ → ℕ) (R : ℕ → ℝ) (aF aT aA aX aC : ℕ)
    (e1 : Ad.val ⟨17, 0, 0, 52⟩ N = aF) (e2 : Ad.val ⟨13, 30, 3, 52⟩ N = aT)
    (e3 : Ad.val ⟨10, 30, 3, 52⟩ N = aA) (e4 : Ad.val ⟨11, 0, 0, 52⟩ N = aX)
    (e5 : Ad.val ⟨14, 0, 0, 30⟩ N = aC) (h1 : 100 ≤ aF) (h2 : 100 ≤ aT) (h3 : 100 ≤ aA)
    (h4 : 100 ≤ aX) (h5 : 100 ≤ aC) (h6 : aT ≠ aC) :
    run N frzL R aC = R aC + R aF * R aT * (R aA * R aX) ∧
    run N frzL R aT = R aT - R aF * R aT ∧
    ∀ a, ¬ (31 ≤ a ∧ a < 40) → a ≠ aT → a ≠ aC → run N frzL R a = R a := by
  refine ⟨?_, ?_, fun a ha hT hC => ?_⟩
  all_goals
    unfold frzL
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, e2, e3, e4, e5, Function.update_self,
        Function.update_of_ne]
    rw [run_nil]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma frzS_spec (i : Fin m) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (T Fz : Finset (Fin n))
    (c : ℝ) (s : Mem) (hB : Base2 m n s) (c30 : s.N 30 = i) (hin : RowIn A x i s.R)
    (hF : ∀ j : Fin n, s.R (bH m n + j) = ind Fz j) (hTC : TC i s.R T c) :
    H frzS s (fun s' => TC i s'.R (T \ Fz) (c + ∑ j ∈ T ∩ Fz, A i j * x j) ∧
      RowFr m n i s.R s'.R ∧ ∀ y ≤ 31, s'.N y = s.N y) (n * 5) := by
  have lb : bx m n + n + n = bT m n ∧ bc m n + m + m < bH m n ∧ bT m n ≤ bc m n ∧
      102 ≤ bx m n ∧ bx m n ≤ bc m n := by
    have l := lay m n
    omega
  obtain ⟨l1, l2, l3, l4, l5⟩ := lb
  set f : ℕ → ℝ := fun j => if h : j < n then
    (if (⟨j, h⟩ : Fin n) ∈ T ∩ Fz then A i ⟨j, h⟩ * x ⟨j, h⟩ else 0) else 0 with hf
  have main := H_forR (c := 52) (bnd := 3) (K := n) (r := 5) (body := code frzL)
    (fun k R => R (bc m n + i) = c + ∑ j ∈ range k, f j ∧
      (∀ j : Fin n, R (bT m n + i * n + j) = if j.val < k then ind (T \ Fz) j else ind T j) ∧
      RowFr m n i s.R R)
    (by decide) (by decide) s hB.idx.i0 hB.idx.i1 hB.idx.i3
    ⟨by simpa using hTC.2, fun j => by rw [if_neg (Nat.not_lt_zero _)]; exact hTC.1 j,
      RowFr.refl _ _⟩
    (fun k hk y ⟨J1, J2, J3⟩ hc hN => by
      have h0 : y.N 0 = 0 := by rw [hN 0 (by decide), hB.idx.i0]
      have h1 : y.N 1 = 1 := by rw [hN 1 (by decide), hB.idx.i1]
      have h3 : y.N 3 = n := by rw [hN 3 (by decide), hB.idx.i3]
      have h30 : y.N 30 = i := by rw [hN 30 (by decide), c30]
      have eF : Ad.val ⟨17, 0, 0, 52⟩ y.N = bH m n + k :=
        ad_vec _ _ _ _ _ h0 (by rw [hN 17 (by decide), hB.idx.i17]) hc
      have eT : Ad.val ⟨13, 30, 3, 52⟩ y.N = bT m n + i * n + k :=
        ad_mat _ _ _ _ _ _ _ h3 (by rw [hN 13 (by decide), hB.idx.i13]) h30 hc
      have eA : Ad.val ⟨10, 30, 3, 52⟩ y.N = 102 + i * n + k :=
        ad_mat _ _ _ _ _ _ _ h3 (by rw [hN 10 (by decide), hB.idx.i10]) h30 hc
      have eX : Ad.val ⟨11, 0, 0, 52⟩ y.N = bx m n + k :=
        ad_vec _ _ _ _ _ h0 (by rw [hN 11 (by decide), hB.idx.i11]) hc
      have eC : Ad.val ⟨14, 0, 0, 30⟩ y.N = bc m n + i :=
        ad_vec _ _ _ _ _ h0 (by rw [hN 14 (by decide), hB.idx.i14]) h30
      have bA := cA i ⟨k, hk⟩
      have bT' := cT i ⟨k, hk⟩
      simp only at bA bT'
      have hi := i.isLt
      have hin' := hin.congr J3
      have vF : y.R (bH m n + k) = ind Fz ⟨k, hk⟩ := by
        rw [J3 _ (by unfold Reg; omega) (fun j => by
          have := cT i j; omega) (by omega)]
        exact hF ⟨k, hk⟩
      have vT : y.R (bT m n + i * n + k) = ind T ⟨k, hk⟩ := by
        have := J2 ⟨k, hk⟩
        rwa [if_neg (lt_irrefl k)] at this
      obtain ⟨vc, vt, vfr⟩ := run_frz y.N y.R _ _ _ _ _ eF eT eA eX eC (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      refine H_codeK (c := 52) (by simp [frzL, RI.ok, Ad.ok]) h0 h1
        (by simp [frzL, cost, RI.cost]) (by decide) (fun y' R' N' => ⟨⟨?_, fun j => ?_, ?_⟩,
          fun z hz => N' z (by omega)⟩)
      · rw [R', vc, J1, vF, vT, hin'.a ⟨k, hk⟩, hin'.x ⟨k, hk⟩, sum_range_succ, hf]
        simp only [dif_pos hk, ind, mem_inter]
        by_cases a : (⟨k, hk⟩ : Fin n) ∈ T <;> by_cases b : (⟨k, hk⟩ : Fin n) ∈ Fz <;>
          simp [a, b] <;> ring
      · have hj := j.isLt
        have bTj := cT i j
        rw [R']
        by_cases e : j.val = k
        · have e' : (⟨k, hk⟩ : Fin n) = j := Fin.ext e.symm
          rw [if_pos (by omega), show bT m n + i * n + j.val = bT m n + i * n + k by omega, vt,
            vF, vT, e']
          simp only [ind, mem_sdiff]
          by_cases a : j ∈ T <;> by_cases b : j ∈ Fz <;> simp [a, b]
        · rw [vfr _ (by omega) (by omega) (by omega), J2 j]
          by_cases hlt : j.val < k
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      · refine J3.trans (fun a ha hT' hC' => ?_)
        rw [R']
        exact vfr a (fun h => ha (by unfold Reg; omega)) (hT' ⟨k, hk⟩) hC')
  refine main.mono (fun s' ⟨⟨a, b, c'⟩, N'⟩ => ⟨⟨fun j => ?_, ?_⟩, c', fun y hy => N' y (by omega)⟩)
    (by omega)
  · rw [b j, if_pos j.isLt]
  · rw [a]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range f n]
    have e : ∀ j : Fin n, f j = if j ∈ T ∩ Fz then A i j * x j else 0 := fun j => by
      simp only [hf, dif_pos j.isLt, Fin.eta]
    rw [sum_congr rfl (fun j _ => e j), sum_ite_mem, univ_inter]

/-! ### Dominant-entry removal -/

def domTest : List RI :=
  [.load 31 ⟨13, 30, 3, 52⟩, .load 32 ⟨10, 30, 3, 52⟩, .mul 33 32 32, .mul 34 31 33, .sub 35 11 42,
    .mul 36 34 35]

def domAct : List RI :=
  [.load 37 ⟨11, 0, 0, 52⟩, .load 38 ⟨14, 0, 0, 30⟩, .load 32 ⟨10, 30, 3, 52⟩, .mul 39 32 37,
    .add 38 38 39, .store ⟨14, 0, 0, 30⟩ 38, .store ⟨13, 30, 3, 52⟩ 10, .add 42 11 10]

def domScan : Stmt := forN 52 3 (.seq (code domTest) (.ite (.rlt 41 36) (code domAct) .skip))

def domS : Stmt := .seq qS (.seq (code [.div 41 30 14, .const 42 0]) domScan)

lemma run_domTest (N : ℕ → ℕ) (R : ℕ → ℝ) (aT aA : ℕ) (e1 : Ad.val ⟨13, 30, 3, 52⟩ N = aT)
    (e2 : Ad.val ⟨10, 30, 3, 52⟩ N = aA) (h1 : 100 ≤ aT) (h2 : 100 ≤ aA) :
    run N domTest R 36 = R aT * (R aA * R aA) * (R 11 - R 42) ∧
    ∀ a, ¬ (31 ≤ a ∧ a < 37) → run N domTest R a = R a := by
  refine ⟨?_, fun a ha => ?_⟩
  all_goals
    unfold domTest
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self,
        Function.update_of_ne]
    rw [run_nil]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma run_domAct (N : ℕ → ℕ) (R : ℕ → ℝ) (aT aA aX aC : ℕ)
    (e2 : Ad.val ⟨13, 30, 3, 52⟩ N = aT)
    (e3 : Ad.val ⟨10, 30, 3, 52⟩ N = aA) (e4 : Ad.val ⟨11, 0, 0, 52⟩ N = aX)
    (e5 : Ad.val ⟨14, 0, 0, 30⟩ N = aC) (h2 : 100 ≤ aT) (h3 : 100 ≤ aA)
    (h4 : 100 ≤ aX) (h5 : 100 ≤ aC) (h6 : aT ≠ aC) :
    run N domAct R aC = R aC + R aA * R aX ∧ run N domAct R aT = R 10 ∧
    run N domAct R 42 = R 11 + R 10 ∧
    ∀ a, ¬ (31 ≤ a ∧ a < 40) → a ≠ 42 → a ≠ aT → a ≠ aC → run N domAct R a = R a := by
  refine ⟨?_, ?_, ?_, fun a ha h42 hT hC => ?_⟩
  all_goals
    unfold domAct
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e2, e3, e4, e5, Function.update_self,
        Function.update_of_ne]
    rw [run_nil]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

/-- The state of the scan after the columns `< k`: has an entry been removed? -/
structure Scan (i : Fin m) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (T : Finset (Fin n))
    (c thr : ℝ) (k : ℕ) (R : ℕ → ℝ) : Prop where
  none : (∀ j ∈ T, j.val < k → ¬ thr < A i j ^ 2) → R 42 = 0 ∧ TC i R T c
  some : ∀ j ∈ T, j.val < k → thr < A i j ^ 2 →
    (∀ j' ∈ T, j'.val < j.val → ¬ thr < A i j' ^ 2) →
    R 42 = 1 ∧ TC i R (T.erase j) (c + A i j * x j)

lemma domScan_spec (i : Fin m) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (T : Finset (Fin n))
    (c thr : ℝ) (hthr : 0 ≤ thr) (s : Mem) (hB : Base2 m n s) (c30 : s.N 30 = i)
    (hin : RowIn A x i s.R) (hTC : TC i s.R T c) (h41 : s.R 41 = thr) (h42 : s.R 42 = 0) :
    H domScan s (fun s' => Scan i A x T c thr n s'.R ∧
      RowFr m n i s.R s'.R ∧ ∀ y ≤ 31, s'.N y = s.N y) (n * 8) := by
  have lb : bx m n + n + n = bT m n ∧ bc m n + m + m < bH m n ∧ bT m n ≤ bc m n ∧
      102 ≤ bx m n ∧ bx m n ≤ bc m n := by
    have l := lay m n
    omega
  obtain ⟨l1, l2, l3, l4, l5⟩ := lb
  have main := H_forR (c := 52) (bnd := 3) (K := n) (r := 8)
    (body := .seq (code domTest) (.ite (.rlt 41 36) (code domAct) .skip))
    (fun k R => Scan i A x T c thr k R ∧ RowFr m n i s.R R ∧ R 41 = thr ∧ R 10 = 0 ∧ R 11 = 1 ∧
      (R 42 = 0 ∨ R 42 = 1) ∧ (R 42 = 0 → (∀ j ∈ T, j.val < k → ¬ thr < A i j ^ 2)) ∧
      (R 42 = 0 → TC i R T c) ∧ (∀ j : Fin n, k ≤ j.val → R (bT m n + i * n + j) = ind T j ∨
        (R 42 = 1 ∧ ∃ j0 : Fin n, j0.val < k ∧ R (bT m n + i * n + j) = ind (T.erase j0) j)))
    (by decide) (by decide) s hB.idx.i0 hB.idx.i1 hB.idx.i3
    ⟨⟨fun _ => ⟨h42, hTC⟩, fun j _ h => absurd h (Nat.not_lt_zero _)⟩, RowFr.refl _ _, h41,
      hB.cst.c0, hB.cst.c1, Or.inl h42, fun _ j _ h => absurd h (Nat.not_lt_zero _),
      fun _ => hTC, fun j _ => Or.inl (hTC.1 j)⟩
    (fun k hk y ⟨J1, J2, J3, J4, J5, J6, J7, J8, J9⟩ hc hN => by
      have h0 : y.N 0 = 0 := by rw [hN 0 (by decide), hB.idx.i0]
      have h1 : y.N 1 = 1 := by rw [hN 1 (by decide), hB.idx.i1]
      have h3 : y.N 3 = n := by rw [hN 3 (by decide), hB.idx.i3]
      have h30 : y.N 30 = i := by rw [hN 30 (by decide), c30]
      have eT : Ad.val ⟨13, 30, 3, 52⟩ y.N = bT m n + i * n + k :=
        ad_mat _ _ _ _ _ _ _ h3 (by rw [hN 13 (by decide), hB.idx.i13]) h30 hc
      have eA : Ad.val ⟨10, 30, 3, 52⟩ y.N = 102 + i * n + k :=
        ad_mat _ _ _ _ _ _ _ h3 (by rw [hN 10 (by decide), hB.idx.i10]) h30 hc
      have eX : Ad.val ⟨11, 0, 0, 52⟩ y.N = bx m n + k :=
        ad_vec _ _ _ _ _ h0 (by rw [hN 11 (by decide), hB.idx.i11]) hc
      have eC : Ad.val ⟨14, 0, 0, 30⟩ y.N = bc m n + i :=
        ad_vec _ _ _ _ _ h0 (by rw [hN 14 (by decide), hB.idx.i14]) h30
      have bA := cA i ⟨k, hk⟩
      have bT' := cT i ⟨k, hk⟩
      simp only at bA bT'
      have hi := i.isLt
      have hin' := hin.congr J2
      set kk : Fin n := ⟨k, hk⟩ with hkk
      obtain ⟨v36, F1⟩ := run_domTest y.N y.R _ _ eT eA (by omega) (by omega)
      have s1 : H (code domTest) y (fun y1 => y1.R = run y.N domTest y.R ∧
          ∀ z < 100, y1.N z = y.N z) 4 :=
        (H_code domTest (by simp [domTest, RI.ok, Ad.ok]) y h0 h1).mono (fun _ h => h)
          (by simp [domTest, cost, RI.cost])
      refine (H.seq (r2 := 4) s1 (fun y1 ⟨R1, N1⟩ => ?_)).mono (fun _ h => h) le_rfl
      have G1 : ∀ a, ¬ (31 ≤ a ∧ a < 37) → y1.R a = y.R a := fun a ha => by
        rw [R1]; exact F1 a ha
      have h01 : y1.N 0 < y1.N 1 := by
        rw [N1 0 (by decide), N1 1 (by decide), h0, h1]; exact Nat.one_pos
      have aT : y.R (102 + i * n + k) = A i kk := hin'.a kk
      -- the value of the test
      have key : thr < y1.R 36 ↔ y.R 42 = 0 ∧ kk ∈ T ∧ thr < A i kk ^ 2 := by
        rw [R1, v36, aT, J5, ← pow_two]
        rcases J6 with e0 | e1
        · have tk : y.R (bT m n + i * n + k) = ind T kk := (J8 e0).1 kk
          rw [tk, e0]
          unfold ind
          by_cases a : kk ∈ T
          · simp [a]
          · simp [a, not_lt.2 hthr]
        · rw [e1, sub_self, mul_zero]
          simp [not_lt.2 hthr]
      have c36 : y1.R 41 = thr := by rw [G1 41 (by omega), J3]
      refine (H_when (c := .rlt 41 36) (a := code domAct) (r := 3) h01 (fun hh => ?_)
        (fun hh => ?_)).mono (fun _ h => h) (by simp [Cond.cost])
      · -- the entry is removed
        have hh' : thr < y1.R 36 := by
          have : y1.R 41 < y1.R 36 := hh
          rwa [c36] at this
        obtain ⟨e0, kT, kbig⟩ := key.1 hh'
        have tc := J8 e0
        have nob := J7 e0
        have eT1 : Ad.val ⟨13, 30, 3, 52⟩ y1.N = bT m n + i * n + k := by
          rw [Ad_val_congr _ (by simp [Ad.ok]) y.N y1.N N1, eT]
        have eA1 : Ad.val ⟨10, 30, 3, 52⟩ y1.N = 102 + i * n + k := by
          rw [Ad_val_congr _ (by simp [Ad.ok]) y.N y1.N N1, eA]
        have eX1 : Ad.val ⟨11, 0, 0, 52⟩ y1.N = bx m n + k := by
          rw [Ad_val_congr _ (by simp [Ad.ok]) y.N y1.N N1, eX]
        have eC1 : Ad.val ⟨14, 0, 0, 30⟩ y1.N = bc m n + i := by
          rw [Ad_val_congr _ (by simp [Ad.ok]) y.N y1.N N1, eC]
        obtain ⟨vc, vt, v42, vfr⟩ := run_domAct y1.N y1.R _ _ _ _ eT1 eA1 eX1 eC1 (by omega)
          (by omega) (by omega) (by omega) (by omega)
        have y1c : y1.R (bc m n + i) = c := by rw [G1 _ (by omega)]; exact tc.2
        have y1a : y1.R (102 + i * n + k) = A i kk := by rw [G1 _ (by omega)]; exact aT
        have y1x : y1.R (bx m n + k) = x kk := by rw [G1 _ (by omega)]; exact hin'.x kk
        have y110 : y1.R 10 = 0 := by rw [G1 10 (by omega), J4]
        have y111 : y1.R 11 = 1 := by rw [G1 11 (by omega), J5]
        refine H_codeK (c := 52) (by simp [domAct, RI.ok, Ad.ok]) (by rw [N1 0 (by decide), h0])
          (by rw [N1 1 (by decide), h1]) (by simp [domAct, cost, RI.cost]) (by decide)
          (fun y2 R2 N2 => ?_)
        have z42 : y2.R 42 = 1 := by rw [R2, v42, y111, y110, add_zero]
        have tcn : TC i y2.R (T.erase kk) (c + A i kk * x kk) := by
          refine ⟨fun j => ?_, by rw [R2, vc, y1c, y1a, y1x]⟩
          have bj := cT i j
          have hj := j.isLt
          by_cases e : j.val = k
          · have e' : j = kk := Fin.ext e
            rw [R2, show bT m n + i * n + j.val = bT m n + i * n + k by omega, vt, y110, e']
            simp [ind]
          · have ne : j ≠ kk := fun h => e (by rw [h])
            rw [R2, vfr _ (by omega) (by omega) (by omega) (by omega), G1 _ (by omega), tc.1 j]
            simp [ind, ne]
        refine ⟨⟨⟨fun h => absurd kbig (h kk kT (Nat.lt_succ_self _)), fun j jT jlt jbig jmin => ?_⟩,
          ?_, ?_, ?_, ?_, Or.inr z42, fun h => by rw [z42] at h; exact absurd h one_ne_zero,
          fun h => by rw [z42] at h; exact absurd h one_ne_zero, fun j hj => ?_⟩,
          fun z hz => by rw [N2 z (by omega), N1 z (by omega)]⟩
        · have : j = kk := by
            rcases Nat.lt_succ_iff_lt_or_eq.1 jlt with h | h
            · exact absurd jbig (nob j jT h)
            · exact Fin.ext h
          rw [this]; exact ⟨z42, tcn⟩
        · refine J2.trans (fun a ha hT' hC' => ?_)
          rw [R2, vfr a (fun h => ha (by unfold Reg; omega)) (fun h => ha (by unfold Reg; omega))
            (hT' kk) hC', G1 a (fun h => ha (by unfold Reg; omega))]
        · rw [R2, vfr 41 (by omega) (by omega) (by omega) (by omega), c36]
        · rw [R2, vfr 10 (by omega) (by omega) (by omega) (by omega), y110]
        · rw [R2, vfr 11 (by omega) (by omega) (by omega) (by omega), y111]
        · exact Or.inr ⟨z42, kk, Nat.lt_succ_self _, tcn.1 j⟩
      · -- nothing happens
        have hh' : ¬ thr < y1.R 36 := by
          intro h
          exact hh (show y1.R 41 < y1.R 36 by rwa [c36])
        have keep : ∀ a, ¬ Reg a → y1.R a = y.R a := fun a ha =>
          G1 a (fun h => ha (by unfold Reg; omega))
        have e42 : y1.R 42 = y.R 42 := G1 42 (by omega)
        have nob : y.R 42 = 0 → ∀ j ∈ T, j.val < k + 1 → ¬ thr < A i j ^ 2 := by
          intro e0 j jT jlt jbig
          rcases Nat.lt_succ_iff_lt_or_eq.1 jlt with h | h
          · exact J7 e0 j jT h jbig
          · have : j = kk := Fin.ext h
            subst this
            exact hh' (key.2 ⟨e0, jT, jbig⟩)
        refine ⟨⟨⟨fun h => ?_, fun j jT jlt jbig jmin => ?_⟩, J2.trans (RowFr.ofReg keep), c36,
          by rw [G1 10 (by omega), J4], by rw [G1 11 (by omega), J5], by rw [e42]; exact J6,
          fun h => nob (e42 ▸ h), fun h => (J8 (e42 ▸ h)).congr keep, fun j hj => ?_⟩,
          fun z hz => N1 z (by omega)⟩
        · have := J1.none (fun j jT jlt => h j jT (by omega))
          exact ⟨by rw [e42]; exact this.1, this.2.congr keep⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 jlt with h | h
          · have := J1.some j jT h jbig jmin
            exact ⟨by rw [e42]; exact this.1, this.2.congr keep⟩
          · have e : j = kk := Fin.ext h
            subst e
            rcases J6 with e0 | e1
            · exact absurd (key.2 ⟨e0, jT, jbig⟩) hh'
            · -- an earlier entry was removed, so `kk` is not the least
              exfalso
              have : ∃ j' ∈ T, j'.val < k ∧ thr < A i j' ^ 2 := by
                by_contra hc'
                push Not at hc'
                have := (J1.none (fun j' j'T j'lt => not_lt.2 (hc' j' j'T j'lt))).1
                rw [this] at e1; exact zero_ne_one e1
              obtain ⟨j', j'T, j'lt, j'big⟩ := this
              exact jmin j' j'T j'lt j'big
        · have bj := cT i j
          rw [keep _ (by unfold Reg; omega)]
          rcases J9 j (by omega) with h | ⟨a, j0, b, c'⟩
          · exact Or.inl h
          · exact Or.inr ⟨by rw [e42]; exact a, j0, by omega, c'⟩)
  exact main.mono (fun s' ⟨⟨a, b, _⟩, N'⟩ => ⟨a, b, fun y hy => N' y (by omega)⟩) (by omega)

/-- The scan result is one `domRound`. -/
lemma scan_round (i : Fin m) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (t : Finset (Fin n) × ℝ × Finset (Fin n)) (R : ℕ → ℝ)
    (h : Scan i A x t.1 t.2.1 ((∑ k ∈ t.1, A i k ^ 2) / K) n R) :
    TC i R (domRound A x i t).1 (domRound A x i t).2.1 := by
  unfold domRound
  split_ifs with hne
  · set j := (t.1.filter (fun j => (∑ k ∈ t.1, A i k ^ 2) / K < A i j ^ 2)).min' hne with hj
    have mem := Finset.min'_mem _ hne
    rw [← hj, mem_filter] at mem
    refine (h.some j mem.1 j.isLt mem.2 (fun j' j'T j'lt big => ?_)).2
    have := Finset.min'_le (t.1.filter (fun j => (∑ k ∈ t.1, A i k ^ 2) / K < A i j ^ 2)) j'
      (mem_filter.2 ⟨j'T, big⟩)
    rw [← hj] at this
    exact absurd j'lt (not_lt.2 this)
  · refine (h.none (fun j jT _ big => hne ⟨j, mem_filter.2 ⟨jT, big⟩⟩)).2

lemma domS_spec (i : Fin m) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (t : Finset (Fin n) × ℝ × Finset (Fin n))
    (s : Mem) (hB : Base2 m n s) (c30 : s.N 30 = i)
    (hin : RowIn A x i s.R) (hTC : TC i s.R t.1 t.2.1) :
    H domS s (fun s' => TC i s'.R (domRound A x i t).1 (domRound A x i t).2.1 ∧
      RowFr m n i s.R s'.R ∧ ∀ y ≤ 31, s'.N y = s.N y) (n * 11 + 1) := by
  unfold domS
  have s1 := qS_spec i A t.1 s hB c30 hin.a hTC.1
  refine (H.seq (r2 := 1 + n * 8) s1 (fun s1' ⟨v, F, N⟩ => ?_)).mono (fun _ h => h) (by omega)
  have F' : ∀ a, ¬ Reg a → s1'.R a = s.R a := fun a ha =>
    F a (fun h => ha (by unfold Reg; omega))
  have hB1 : Base2 m n s1' := hB.congr (fun y hy => N y (by omega))
    (fun a _ h => F a (by omega))
  set thr := (∑ k ∈ t.1, A i k ^ 2) / K with hthr
  have thr0 : 0 ≤ thr := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by unfold K; norm_num)
  have s2 : H (code [.div 41 30 14, .const 42 0]) s1' (fun s2' => s2'.R 41 = thr ∧ s2'.R 42 = 0 ∧
      (∀ a, a ≠ 41 → a ≠ 42 → s2'.R a = s1'.R a) ∧ ∀ y < 100, s2'.N y = s1'.N y) 1 := by
    refine H_codeK (c := 50) (by simp [RI.ok]) hB1.idx.i0 hB1.idx.i1 (by simp [cost, RI.cost])
      (by decide) (fun s2' R2 N2 => ⟨?_, ?_, fun a a1 a2 => ?_, N2⟩)
    · rw [R2]
      simp only [run, List.foldl, RI.sem]
      rw [Function.update_of_ne (by decide), Function.update_self, v, hB1.cst.c16, hthr]
      rfl
    · rw [R2]; simp [run, RI.sem]
    · rw [R2]
      simp only [run, List.foldl, RI.sem]
      rw [Function.update_of_ne a2, Function.update_of_ne a1]
  refine H.seq s2 (fun s2' ⟨a41, a42, F2, N2⟩ => ?_)
  have F2' : ∀ a, ¬ Reg a → s2'.R a = s.R a := fun a ha => by
    rw [F2 a (fun h => ha (by unfold Reg; omega)) (fun h => ha (by unfold Reg; omega)), F' a ha]
  have hB2 : Base2 m n s2' := hB1.congr (fun y hy => N2 y (by omega))
    (fun a _ h => F2 a (by omega) (by omega))
  have s3 := domScan_spec i A x t.1 t.2.1 thr thr0 s2' hB2
    (by rw [N2 30 (by decide), N 30 (by decide), c30]) (hin.congr (RowFr.ofReg F2'))
    (hTC.congr F2') a41 a42
  refine s3.mono (fun s3' ⟨sc, fr, N3⟩ => ⟨scan_round i A x t _ sc,
    (RowFr.ofReg F2').trans fr, fun y hy => ?_⟩) le_rfl
  rw [N3 y hy, N2 y (by omega), N y hy]

def domsS : Stmt := forN 31 3 domS

lemma domsS_spec (i : Fin m) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (t : Finset (Fin n) × ℝ × Finset (Fin n))
    (s : Mem) (hB : Base2 m n s) (c30 : s.N 30 = i)
    (hin : RowIn A x i s.R) (hTC : TC i s.R t.1 t.2.1) :
    H domsS s (fun s' => TC i s'.R (domRemove A x i t).1 (domRemove A x i t).2.1 ∧
      RowFr m n i s.R s'.R ∧ ∀ y ≤ 30, s'.N y = s.N y) (n * (n * 11 + 1)) := by
  have main := H.for_ (c := 31) (bnd := 3) (K := n) (r := n * 11 + 1) (body := domS)
    (J := fun k s' => TC i s'.R ((domRound A x i)^[k] t).1 ((domRound A x i)^[k] t).2.1 ∧
      RowFr m n i s.R s'.R ∧ (∀ a, 10 ≤ a → a < 15 → s'.R a = s.R a))
    (by decide) (by decide) s hB.idx.i0 hB.idx.i1 hB.idx.i3
    (fun _ _ _ h => h) ⟨hTC, RowFr.refl _ _, fun _ _ _ => rfl⟩
    (fun k hk y ⟨J1, J2, J3⟩ hc hN => by
      have hBy : Base2 m n y := hB.congr (fun z hz => hN z (by omega)) J3
      have s1 := domS_spec i A x ((domRound A x i)^[k] t) y hBy
        (by rw [hN 30 (by decide), c30]) (hin.congr J2) J1
      -- the constants are preserved
      have cst : H domS y (fun y' => ∀ a, 10 ≤ a → a < 15 → y'.R a = y.R a) (n * 11 + 1) →
          True := fun _ => trivial
      refine (s1.mono (fun y' ⟨a, b, c⟩ => ?_) le_rfl)
      refine ⟨⟨?_, J2.trans b, fun a' h1 h2 => ?_⟩, c⟩
      · rw [Function.iterate_succ_apply']; exact a
      · have bs := bases m n
        rw [b a' (by unfold Reg; omega) (fun j => by omega) (by omega), J3 a' h1 h2])
  exact main.mono (fun s' ⟨⟨a, b, _⟩, N'⟩ => ⟨a, b, fun y hy => N' y (by omega)⟩) le_rfl

/-! ### Scales -/

noncomputable def astar (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (T : Finset (Fin n)) : ℝ :=
  if hT : T.Nonempty then T.sup' hT (fun j => |A i j|) else 0

lemma astar_eq (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (T : Finset (Fin n)) (v : ℝ)
    (h0 : 0 ≤ v) (hub : ∀ j ∈ T, |A i j| ≤ v) (hat : v = 0 ∨ ∃ j ∈ T, v = |A i j|) :
    v = astar A i T := by
  unfold astar
  split_ifs with hT
  · refine le_antisymm ?_ (Finset.sup'_le _ _ hub)
    rcases hat with h | ⟨j, hj, h⟩
    · obtain ⟨j, hj⟩ := hT
      rw [h]
      exact (abs_nonneg _).trans (Finset.le_sup' (fun j => |A i j|) hj)
    · rw [h]; exact Finset.le_sup' (fun j => |A i j|) hj
  · rcases hat with h | ⟨j, hj, _⟩
    · exact h
    · exact absurd ⟨j, hj⟩ hT

def amaxBody : Stmt :=
  .seq (code [.load 31 ⟨13, 30, 3, 52⟩, .load 32 ⟨10, 30, 3, 52⟩])
    (.seq (.ite (.rlt 32 10) (code [.sub 32 10 32]) .skip)
      (.seq (code [.mul 33 31 32]) (.ite (.rlt 43 33) (code [.add 43 33 10]) .skip)))

def amaxS : Stmt := .seq (code [.const 43 0]) (forN 52 3 amaxBody)

lemma amaxS_spec (i : Fin m) (A : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin n))
    (s : Mem) (hB : Base2 m n s) (c30 : s.N 30 = i)
    (hA : ∀ j : Fin n, s.R (102 + i * n + j) = A i j)
    (hT : ∀ j : Fin n, s.R (bT m n + i * n + j) = ind T j) :
    H amaxS s (fun s' => s'.R 43 = astar A i T ∧
      (∀ a, ¬ (31 ≤ a ∧ a < 34) → a ≠ 43 → s'.R a = s.R a) ∧ ∀ y ≤ 31, s'.N y = s.N y)
      (n * 5) := by
  have l := lay m n
  have s0 : H (code [.const 43 0]) s (fun s' => s'.R 43 = 0 ∧ (∀ a, a ≠ 43 → s'.R a = s.R a) ∧
      ∀ y < 100, s'.N y = s.N y) 0 := by
    refine H_codeK (c := 50) (by simp [RI.ok]) hB.idx.i0 hB.idx.i1 (by simp [cost, RI.cost])
      (by decide) (fun s' R' N' => ⟨?_, fun a ha => ?_, N'⟩)
    · rw [R']; simp [run, RI.sem]
    · rw [R']; simp [run, RI.sem, Function.update_of_ne ha]
  unfold amaxS
  refine (H.seq (r2 := n * 5) s0 (fun y0 ⟨z, F0, N0⟩ => ?_)).mono (fun _ h => h) (by omega)
  have h0 : y0.N 0 = 0 := by rw [N0 0 (by decide), hB.idx.i0]
  have h1 : y0.N 1 = 1 := by rw [N0 1 (by decide), hB.idx.i1]
  have h3 : y0.N 3 = n := by rw [N0 3 (by decide), hB.idx.i3]
  have main := H_forR (c := 52) (bnd := 3) (K := n) (r := 5) (body := amaxBody)
    (fun k R => (0 ≤ R 43) ∧ (∀ j ∈ T, j.val < k → |A i j| ≤ R 43) ∧
      (R 43 = 0 ∨ ∃ j ∈ T, R 43 = |A i j|) ∧
      ∀ a, ¬ (31 ≤ a ∧ a < 34) → a ≠ 43 → R a = s.R a)
    (by decide) (by decide) y0 h0 h1 h3
    ⟨by rw [z], fun j _ h => absurd h (Nat.not_lt_zero _), Or.inl z,
      fun a _ ha => F0 a ha⟩
    (fun k hk y ⟨J1, J2, J3, J4⟩ hc hN => by
      have g0 : y.N 0 = 0 := by rw [hN 0 (by decide), h0]
      have g1 : y.N 1 = 1 := by rw [hN 1 (by decide), h1]
      have g3 : y.N 3 = n := by rw [hN 3 (by decide), h3]
      have g30 : y.N 30 = i := by rw [hN 30 (by decide), N0 30 (by decide), c30]
      have eT : Ad.val ⟨13, 30, 3, 52⟩ y.N = bT m n + i * n + k :=
        ad_mat _ _ _ _ _ _ _ g3 (by rw [hN 13 (by decide), N0 13 (by decide), hB.idx.i13]) g30 hc
      have eA : Ad.val ⟨10, 30, 3, 52⟩ y.N = 102 + i * n + k :=
        ad_mat _ _ _ _ _ _ _ g3 (by rw [hN 10 (by decide), N0 10 (by decide), hB.idx.i10]) g30 hc
      have bA := cA i ⟨k, hk⟩
      have bT' := cT i ⟨k, hk⟩
      simp only at bA bT'
      set kk : Fin n := ⟨k, hk⟩ with hkk
      have vT : y.R (bT m n + i * n + k) = ind T kk := by
        rw [J4 _ (by omega) (by omega)]; exact hT kk
      have vA : y.R (102 + i * n + k) = A i kk := by
        rw [J4 _ (by omega) (by omega)]; exact hA kk
      have y10 : y.R 10 = 0 := by rw [J4 10 (by omega) (by omega), hB.cst.c0]
      have s1 : H (code [.load 31 ⟨13, 30, 3, 52⟩, .load 32 ⟨10, 30, 3, 52⟩]) y
          (fun y1 => y1.R 31 = ind T kk ∧ y1.R 32 = A i kk ∧
            (∀ a, a ≠ 31 → a ≠ 32 → y1.R a = y.R a) ∧ ∀ z < 100, y1.N z = y.N z) 0 := by
        refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok]) g0 g1 (by simp [cost, RI.cost])
          (by decide) (fun y1 R1 N1 => ?_)
        have e : y1.R = Function.update (Function.update y.R 31 (ind T kk)) 32 (A i kk) := by
          rw [R1]
          simp only [run, List.foldl, RI.sem, eT, eA, vT]
          rw [Function.update_of_ne (by omega), vA]
        refine ⟨?_, ?_, fun a a1 a2 => ?_, N1⟩
        · rw [e, Function.update_of_ne (by decide), Function.update_self]
        · rw [e, Function.update_self]
        · rw [e, Function.update_of_ne a2, Function.update_of_ne a1]
      unfold amaxBody
      refine (H.seq (r2 := 5) s1 (fun y1 ⟨v31, v32, F1, N1⟩ => ?_)).mono (fun _ h => h) (by omega)
      have j01 : y1.N 0 < y1.N 1 := by
        rw [N1 0 (by decide), N1 1 (by decide), g0, g1]; exact Nat.one_pos
      have s2 : H (.ite (.rlt 32 10) (code [.sub 32 10 32]) .skip) y1
          (fun y2 => y2.R 32 = |A i kk| ∧ (∀ a, a ≠ 32 → y2.R a = y1.R a) ∧
            ∀ z < 100, y2.N z = y1.N z) 2 := by
        have y110 : y1.R 10 = 0 := by rw [F1 10 (by decide) (by decide), y10]
        refine (H_when (c := .rlt 32 10) (r := 1) j01 (fun h => ?_) (fun h => ?_)).mono
          (fun _ h => h) (by simp [Cond.cost])
        · have hneg : A i kk < 0 := by
            have : y1.R 32 < y1.R 10 := h
            rwa [v32, y110] at this
          refine H_codeK (c := 50) (by simp [RI.ok]) (by rw [N1 0 (by decide), g0])
            (by rw [N1 1 (by decide), g1]) (by simp [cost, RI.cost]) (by decide)
            (fun y2 R2 N2 => ⟨?_, fun a ha => ?_, N2⟩)
          · rw [R2]; simp [run, RI.sem, v32, y110, abs_of_neg hneg]
          · rw [R2]; simp [run, RI.sem, Function.update_of_ne ha]
        · have hnn : 0 ≤ A i kk := by
            have : ¬ y1.R 32 < y1.R 10 := h
            rw [v32, y110] at this
            exact not_lt.1 this
          exact ⟨by rw [v32, abs_of_nonneg hnn], fun _ _ => rfl, fun _ _ => rfl⟩
      refine (H.seq (r2 := 3) s2 (fun y2 ⟨w32, F2, N2⟩ => ?_)).mono (fun _ h => h) le_rfl
      have s3 : H (code [.mul 33 31 32]) y2 (fun y3 => y3.R 33 = ind T kk * |A i kk| ∧
          (∀ a, a ≠ 33 → y3.R a = y2.R a) ∧ ∀ z < 100, y3.N z = y2.N z) 1 := by
        refine H_codeK (c := 50) (by simp [RI.ok]) (by rw [N2 0 (by decide), N1 0 (by decide), g0])
          (by rw [N2 1 (by decide), N1 1 (by decide), g1]) (by simp [cost, RI.cost]) (by decide)
          (fun y3 R3 N3 => ⟨?_, fun a ha => ?_, N3⟩)
        · rw [R3]; simp only [run, List.foldl, RI.sem, Function.update_self]
          rw [F2 31 (by decide), v31, w32]
        · rw [R3]; simp [run, RI.sem, Function.update_of_ne ha]
      refine (H.seq (r2 := 2) s3 (fun y3 ⟨v33, F3, N3⟩ => ?_)).mono (fun _ h => h) le_rfl
      have G : ∀ a, ¬ (31 ≤ a ∧ a < 34) → y3.R a = y.R a := fun a ha => by
        rw [F3 a (by omega), F2 a (by omega), F1 a (by omega) (by omega)]
      have N31 : ∀ z < 100, y3.N z = y.N z := fun z hz => by rw [N3 z hz, N2 z hz, N1 z hz]
      have k01 : y3.N 0 < y3.N 1 := by
        rw [N31 0 (by decide), N31 1 (by decide), g0, g1]; exact Nat.one_pos
      have y43 : y3.R 43 = y.R 43 := G 43 (by omega)
      -- the new value
      have upd : ∀ y4 : Mem, y4.R 43 = max (y.R 43) (ind T kk * |A i kk|) →
          (∀ a, a ≠ 43 → y4.R a = y3.R a) → (∀ z < 100, y4.N z = y3.N z) →
          ((0 ≤ y4.R 43) ∧ (∀ j ∈ T, j.val < k + 1 → |A i j| ≤ y4.R 43) ∧
            (y4.R 43 = 0 ∨ ∃ j ∈ T, y4.R 43 = |A i j|) ∧
            ∀ a, ¬ (31 ≤ a ∧ a < 34) → a ≠ 43 → y4.R a = s.R a) ∧
            ∀ z ≤ 52, y4.N z = y.N z := by
        intro y4 v F N4
        refine ⟨⟨?_, fun j jT jlt => ?_, ?_, fun a ha h43 => ?_⟩, fun z hz => ?_⟩
        · rw [v]; exact J1.trans (le_max_left _ _)
        · rw [v]
          rcases Nat.lt_succ_iff_lt_or_eq.1 jlt with h | h
          · exact (J2 j jT h).trans (le_max_left _ _)
          · have e : j = kk := Fin.ext h
            subst e
            refine le_trans ?_ (le_max_right _ _)
            simp [ind, jT]
        · rw [v]
          by_cases h : y.R 43 < ind T kk * |A i kk|
          · rw [max_eq_right h.le]
            by_cases hm : kk ∈ T
            · exact Or.inr ⟨kk, hm, by simp [ind, hm]⟩
            · left; simp [ind, hm]
          · rw [max_eq_left (not_lt.1 h)]; exact J3
        · rw [F a h43, G a ha, J4 a ha h43]
        · rw [N4 z (by omega), N31 z (by omega)]
      refine (H_when (c := .rlt 43 33) (r := 1) k01 (fun h => ?_) (fun h => ?_)).mono
        (fun _ h => h) (by simp [Cond.cost])
      · have h' : y.R 43 < ind T kk * |A i kk| := by
          have : y3.R 43 < y3.R 33 := h
          rwa [y43, v33] at this
        have y310 : y3.R 10 = 0 := by rw [G 10 (by omega), y10]
        refine H_codeK (c := 50) (by simp [RI.ok]) (by rw [N31 0 (by decide), g0])
          (by rw [N31 1 (by decide), g1]) (by simp [cost, RI.cost]) (by decide)
          (fun y4 R4 N4 => upd y4 ?_ (fun a ha => ?_) N4)
        · rw [R4]
          simp only [run, List.foldl, RI.sem, Function.update_self]
          rw [v33, y310, add_zero, max_eq_right h'.le]
        · rw [R4]; simp [run, RI.sem, Function.update_of_ne ha]
      · have h' : ¬ y.R 43 < ind T kk * |A i kk| := by
          intro x
          apply h
          show y3.R 43 < y3.R 33
          rwa [y43, v33]
        exact upd y3 (by rw [y43, max_eq_left (not_lt.1 h')]) (fun _ _ => rfl) (fun _ _ => rfl))
  refine main.mono (fun s' ⟨⟨a, b, c, d⟩, N'⟩ => ⟨?_, d, fun y hy => ?_⟩) le_rfl
  · exact astar_eq A i T _ a (fun j hj => b j hj j.isLt) c
  · rw [N' y (by omega), N0 y (by omega)]

def dblBody : Stmt := .seq (code [.add 43 43 43, .mul 44 43 43]) (.op (.nadd 53 53 1))

def dblS : Stmt :=
  .seq (code [.mul 44 43 43]) (.seq (.op (.nconst 53 0)) (.loop (.rlt 44 30) dblBody))

lemma dblS_spec (q a : ℝ) (K : ℕ) (hK : q ≤ (a * 2 ^ K) ^ 2) (hmin : ∀ k < K, ¬ q ≤ (a * 2 ^ k) ^ 2)
    (s : Mem) (hB : Base2 m n s) (h30 : s.R 30 = q) (h43 : s.R 43 = a) :
    H dblS s (fun s' => s'.R 43 = a * 2 ^ K ∧ (∀ b, b ≠ 43 → b ≠ 44 → s'.R b = s.R b) ∧
      ∀ y ≤ 31, s'.N y = s.N y) (K * 3 + 2) := by
  have s1 : H (code [.mul 44 43 43]) s (fun s' => s'.R 44 = a * a ∧ (∀ b, b ≠ 44 → s'.R b = s.R b) ∧
      ∀ y < 100, s'.N y = s.N y) 1 := by
    refine H_codeK (c := 50) (by simp [RI.ok]) hB.idx.i0 hB.idx.i1 (by simp [cost, RI.cost])
      (by decide) (fun s' R' N' => ⟨?_, fun b hb => ?_, N'⟩)
    · rw [R']; simp [run, RI.sem, h43]
    · rw [R']; simp [run, RI.sem, Function.update_of_ne hb]
  unfold dblS
  refine (H.seq (r2 := K * 3 + 1) s1 (fun s2 ⟨a44, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  set s3 : Mem := s2.setN 53 0 with hs3
  have s4 : H (.op (.nconst 53 0)) s2 (fun s' => s' = s3) 0 := H_op (le_refl _) rfl
  refine (H.seq (r2 := K * 3 + 1) s4 (fun s' hs' => ?_)).mono (fun _ h => h) (by omega)
  rw [hs']
  have N3 : ∀ y, y ≠ 53 → y < 100 → s3.N y = s.N y := fun y hy hy' => by
    simp only [hs3, Mem.setN]; rw [Function.update_of_ne hy, N2 y hy']
  have main := H.loop (c := .rlt 44 30) (body := dblBody)
    (I := fun y => y.N 53 ≤ K ∧ y.R 43 = a * 2 ^ (y.N 53) ∧ y.R 44 = (a * 2 ^ (y.N 53)) ^ 2 ∧
      (∀ b, b ≠ 43 → b ≠ 44 → y.R b = s.R b) ∧ ∀ z ≤ 31, y.N z = s.N z)
    (μ := fun y => K - y.N 53) (r := 2)
    (fun y ⟨_, _, _, _, hN⟩ => by
      rw [hN 0 (by decide), hN 1 (by decide), hB.idx.i0, hB.idx.i1]; exact Nat.one_pos)
    (fun y ⟨I1, I2, I3, I4, I5⟩ hc => by
      have hq : y.R 30 = q := by rw [I4 30 (by decide) (by decide), h30]
      have hlt : (a * 2 ^ (y.N 53)) ^ 2 < q := by
        have : y.R 44 < y.R 30 := hc
        rwa [I3, hq] at this
      have hk : y.N 53 < K := by
        rcases lt_or_eq_of_le I1 with h | h
        · exact h
        · rw [h] at hlt; exact absurd hK (not_le.2 hlt)
      have g0 : y.N 0 = 0 := by rw [I5 0 (by decide), hB.idx.i0]
      have g1 : y.N 1 = 1 := by rw [I5 1 (by decide), hB.idx.i1]
      have t1 : H (code [.add 43 43 43, .mul 44 43 43]) y (fun y1 =>
          y1.R 43 = a * 2 ^ (y.N 53 + 1) ∧ y1.R 44 = (a * 2 ^ (y.N 53 + 1)) ^ 2 ∧
          (∀ b, b ≠ 43 → b ≠ 44 → y1.R b = y.R b) ∧ ∀ z < 100, y1.N z = y.N z) 2 := by
        refine H_codeK (c := 50) (by simp [RI.ok]) g0 g1 (by simp [cost, RI.cost])
          (by decide) (fun y1 R1 N1 => ⟨?_, ?_, fun b b1 b2 => ?_, N1⟩)
        · rw [R1]; simp only [run, List.foldl, RI.sem]
          rw [Function.update_of_ne (by decide), Function.update_self, I2]; ring
        · rw [R1]; simp only [run, List.foldl, RI.sem, Function.update_self]; rw [I2]; ring
        · rw [R1]; simp [run, RI.sem, Function.update_of_ne b1, Function.update_of_ne b2]
      unfold dblBody
      refine (H.seq (r2 := 0) t1 (fun y1 ⟨v43, v44, F1, N1⟩ => ?_)).mono (fun _ h => h) le_rfl
      refine H_op (le_refl _) ?_
      have e53 : ((Op.nadd 53 53 1).eff y1).N 53 = y.N 53 + 1 := by
        simp only [Op.eff, Function.update_self]
        rw [N1 53 (by decide), N1 1 (by decide), g1]
      have eR : ((Op.nadd 53 53 1).eff y1).R = y1.R := rfl
      refine ⟨⟨by rw [e53]; omega, by rw [e53, eR]; exact v43, by rw [e53, eR]; exact v44,
        fun b b1 b2 => by rw [eR, F1 b b1 b2, I4 b b1 b2], fun z hz => ?_⟩, by rw [e53]; omega⟩
      simp only [Op.eff]
      rw [Function.update_of_ne (by omega), N1 z (by omega), I5 z hz])
    s3 (by
      have e53 : s3.N 53 = 0 := by simp [hs3, Mem.setN]
      have eR : s3.R = s2.R := rfl
      refine ⟨by rw [e53]; omega, ?_, ?_, fun b b1 b2 => by rw [eR, F2 b b2], fun z hz => ?_⟩
      · rw [e53, eR, F2 43 (by decide), h43, pow_zero, mul_one]
      · rw [e53, eR, a44, pow_zero, mul_one, pow_two]
      · exact N3 z (by omega) (by omega))
  refine main.mono (fun y ⟨⟨I1, I2, I3, I4, I5⟩, hc⟩ => ⟨?_, I4, I5⟩) ?_
  · have hq : y.R 30 = q := by rw [I4 30 (by decide) (by decide), h30]
    have hge : q ≤ (a * 2 ^ (y.N 53)) ^ 2 := by
      have : ¬ y.R 44 < y.R 30 := hc
      rw [I3, hq] at this
      exact not_lt.1 this
    have : y.N 53 = K := by
      rcases lt_or_eq_of_le I1 with h | h
      · exact absurd hge (hmin _ h)
      · exact h
    rw [I2, this]
  · have e53 : s3.N 53 = 0 := by simp [hs3, Mem.setN]
    simp [e53, Cond.cost]

def chooseS (init : Bool) : Stmt :=
  .seq (bif init then code [.const 45 16] else
      .seq (code [.load 45 ⟨15, 0, 0, 30⟩]) (.ite (.rlt 13 19) (code [.add 45 14 10]) .skip))
    (.seq (.ite (.rlt 43 45) (code [.add 45 43 10]) .skip) (code [.store ⟨15, 0, 0, 30⟩ 45]))

lemma chooseS_spec (init : Bool) (i : Fin m) (qold r0 sc : ℝ) (s : Mem) (hB : Base2 m n s)
    (c30 : s.N 30 = i) (h19 : s.R 19 = qold) (h43 : s.R 43 = sc) (hr : s.R (br m n + i) = r0) :
    H (chooseS init) s (fun s' => s'.R (br m n + i)
        = (if init = true ∨ K ^ 2 < qold then min K sc else min r0 sc) ∧
      (∀ b, b ≠ 45 → b ≠ br m n + i → s'.R b = s.R b) ∧ ∀ y ≤ 31, s'.N y = s.N y) 4 := by
  have l := lay m n
  have eK2 : (K : ℝ) ^ 2 = 256 := by unfold K; norm_num
  have eK : (K : ℝ) = 16 := rfl
  -- first the candidate `K` or `r`
  set base : ℝ := if init = true ∨ K ^ 2 < qold then K else r0 with hbase
  have s1 : H (bif init then code [.const 45 16] else
      .seq (code [.load 45 ⟨15, 0, 0, 30⟩]) (.ite (.rlt 13 19) (code [.add 45 14 10]) .skip)) s
      (fun s' => s'.R 45 = base ∧ (∀ b, b ≠ 45 → s'.R b = s.R b) ∧ ∀ y < 100, s'.N y = s.N y)
      2 := by
    cases init with
    | true =>
        simp only [cond_true]
        refine H_codeK (c := 50) (by simp [RI.ok]) hB.idx.i0 hB.idx.i1 (by simp [cost, RI.cost])
          (by decide) (fun s' R' N' => ⟨?_, fun b hb => ?_, N'⟩)
        · rw [R']; simp [run, RI.sem, hbase, eK]
        · rw [R']; simp [run, RI.sem, Function.update_of_ne hb]
    | false =>
        simp only [cond_false]
        have t1 : H (code [.load 45 ⟨15, 0, 0, 30⟩]) s (fun s' => s'.R 45 = r0 ∧
            (∀ b, b ≠ 45 → s'.R b = s.R b) ∧ ∀ y < 100, s'.N y = s.N y) 0 := by
          have e : Ad.val ⟨15, 0, 0, 30⟩ s.N = br m n + i :=
            ad_vec _ _ _ _ _ hB.idx.i0 hB.idx.i15 c30
          refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hB.idx.i0 hB.idx.i1
            (by simp [cost, RI.cost]) (by decide) (fun s' R' N' => ⟨?_, fun b hb => ?_, N'⟩)
          · rw [R']; simp [run, RI.sem, e, hr]
          · rw [R']; simp [run, RI.sem, Function.update_of_ne hb]
        refine (H.seq (r2 := 2) t1 (fun y ⟨v, F, N⟩ => ?_)).mono (fun _ h => h) le_rfl
        have j01 : y.N 0 < y.N 1 := by
          rw [N 0 (by decide), N 1 (by decide), hB.idx.i0, hB.idx.i1]; exact Nat.one_pos
        have y13 : y.R 13 = 256 := by rw [F 13 (by decide), hB.cst.c256]
        have y19 : y.R 19 = qold := by rw [F 19 (by decide), h19]
        refine (H_when (c := .rlt 13 19) (r := 1) j01 (fun h => ?_) (fun h => ?_)).mono
          (fun _ h => h) (by simp [Cond.cost])
        · have hl : K ^ 2 < qold := by
            have : y.R 13 < y.R 19 := h
            rwa [y13, y19, ← eK2] at this
          refine H_codeK (c := 50) (by simp [RI.ok]) (by rw [N 0 (by decide), hB.idx.i0])
            (by rw [N 1 (by decide), hB.idx.i1]) (by simp [cost, RI.cost]) (by decide)
            (fun y' R' N' => ⟨?_, fun b hb => ?_, fun z hz => by rw [N' z hz, N z hz]⟩)
          · rw [R']; simp only [run, List.foldl, RI.sem, Function.update_self]
            rw [F 14 (by decide), F 10 (by decide), hB.cst.c16, hB.cst.c0, add_zero, hbase,
              if_pos (Or.inr hl), eK]
          · rw [R']; simp only [run, List.foldl, RI.sem]
            rw [Function.update_of_ne hb, F b hb]
        · have hl : ¬ K ^ 2 < qold := by
            intro x
            apply h
            show y.R 13 < y.R 19
            rwa [y13, y19, ← eK2]
          refine ⟨?_, F, N⟩
          rw [v, hbase, if_neg (by simp [hl])]
  unfold chooseS
  refine (H.seq (r2 := 2) s1 (fun s2 ⟨v2, F2, N2⟩ => ?_)).mono (fun _ h => h) le_rfl
  have j01 : s2.N 0 < s2.N 1 := by
    rw [N2 0 (by decide), N2 1 (by decide), hB.idx.i0, hB.idx.i1]; exact Nat.one_pos
  have s3 : H (.ite (.rlt 43 45) (code [.add 45 43 10]) .skip) s2 (fun s3 =>
      s3.R 45 = min base sc ∧ (∀ b, b ≠ 45 → s3.R b = s2.R b) ∧ ∀ y < 100, s3.N y = s2.N y) 2 := by
    have y43 : s2.R 43 = sc := by rw [F2 43 (by decide), h43]
    refine (H_when (c := .rlt 43 45) (r := 1) j01 (fun h => ?_) (fun h => ?_)).mono
      (fun _ h => h) (by simp [Cond.cost])
    · have hl : sc < base := by
        have : s2.R 43 < s2.R 45 := h
        rwa [y43, v2] at this
      refine H_codeK (c := 50) (by simp [RI.ok]) (by rw [N2 0 (by decide), hB.idx.i0])
        (by rw [N2 1 (by decide), hB.idx.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun y' R' N' => ⟨?_, fun b hb => ?_, N'⟩)
      · rw [R']; simp only [run, List.foldl, RI.sem, Function.update_self]
        rw [y43, F2 10 (by decide), hB.cst.c0, add_zero, min_eq_right hl.le]
      · rw [R']; simp [run, RI.sem, Function.update_of_ne hb]
    · have hl : ¬ sc < base := by
        intro x
        apply h
        show s2.R 43 < s2.R 45
        rwa [y43, v2]
      exact ⟨by rw [v2, min_eq_left (not_lt.1 hl)], fun _ _ => rfl, fun _ _ => rfl⟩
  refine (H.seq (r2 := 0) s3 (fun s4 ⟨v4, F4, N4⟩ => ?_)).mono (fun _ h => h) le_rfl
  have N42 : ∀ y < 100, s4.N y = s.N y := fun y hy => by rw [N4 y hy, N2 y hy]
  have e : Ad.val ⟨15, 0, 0, 30⟩ s4.N = br m n + i :=
    ad_vec _ _ _ _ _ (by rw [N42 0 (by decide), hB.idx.i0])
      (by rw [N42 15 (by decide), hB.idx.i15]) (by rw [N42 30 (by decide), c30])
  refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) (by rw [N42 0 (by decide), hB.idx.i0])
    (by rw [N42 1 (by decide), hB.idx.i1]) (by simp [cost, RI.cost]) (by decide)
    (fun s5 R5 N5 => ⟨?_, fun b b45 bne => ?_, fun y hy => by rw [N5 y (by omega), N42 y (by omega)]⟩)
  · rw [R5]; simp only [run, List.foldl, RI.sem, e, Function.update_self, v4, hbase]
    split_ifs <;> rfl
  · rw [R5]; simp only [run, List.foldl, RI.sem, e]
    rw [Function.update_of_ne bne, F4 b b45, F2 b b45]

/-- The scale of a row after cleanup. -/
noncomputable def newr (A : Matrix (Fin m) (Fin n) ℝ) (init : Bool) (i : Fin m) (qold r0 : ℝ)
    (T : Finset (Fin n)) : ℝ :=
  if 0 < ∑ j ∈ T, A i j ^ 2 ∧ ∑ j ∈ T, A i j ^ 2 ≤ K ^ 2 then
    (if init = true ∨ K ^ 2 < qold then min K (scaleCand A i T)
      else min r0 (scaleCand A i T))
  else r0

def scaleS (init : Bool) : Stmt :=
  .seq qS (.seq amaxS (.ite (.rlt 10 30)
    (.ite (.rlt 13 30) .skip (.seq dblS (chooseS init))) .skip))

lemma scale_exists (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (T : Finset (Fin n))
    (hq : 0 < ∑ j ∈ T, A i j ^ 2) :
    ∃ K0 ≤ n, (∑ j ∈ T, A i j ^ 2) ≤ (astar A i T * 2 ^ K0) ^ 2 ∧
      (∀ k < K0, ¬ (∑ j ∈ T, A i j ^ 2) ≤ (astar A i T * 2 ^ k) ^ 2) ∧
      scaleCand A i T = astar A i T * 2 ^ K0 := by
  have hT : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · rw [h] at hq; simp at hq
    · exact h
  have hn : (∑ j ∈ T, A i j ^ 2) ≤ (astar A i T * 2 ^ n) ^ 2 := by
    have h1 : (∑ j ∈ T, A i j ^ 2) ≤ ∑ j ∈ T, astar A i T ^ 2 := by
      refine sum_le_sum (fun j hj => ?_)
      have : |A i j| ≤ astar A i T := by
        unfold astar; rw [dif_pos hT]; exact Finset.le_sup' (fun j => |A i j|) hj
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sum_const, nsmul_eq_mul] at h1
    refine h1.trans ?_
    have h2 : (T.card : ℝ) ≤ (2 ^ n) ^ 2 := by
      have a : T.card ≤ n := by simpa using T.card_le_univ
      have b : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
      have c : (2 : ℕ) ^ n ≤ (2 ^ n) ^ 2 := Nat.le_self_pow (by decide) _
      exact_mod_cast a.trans (b.trans c)
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hex : ∃ k : ℕ, (∑ j ∈ T, A i j ^ 2) ≤ (astar A i T * 2 ^ k) ^ 2 := ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hn, Nat.find_spec hex, fun k hk => Nat.find_min hex hk, ?_⟩
  unfold scaleCand
  show (if hk : ∃ k : ℕ, (∑ j ∈ T, A i j ^ 2) ≤ (astar A i T * 2 ^ k) ^ 2 then
    astar A i T * 2 ^ Nat.find hk else 0) = _
  exact dif_pos hex

lemma scaleS_spec (init : Bool) (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (T : Finset (Fin n))
    (qold r0 : ℝ) (s : Mem) (hB : Base2 m n s) (c30 : s.N 30 = i)
    (hA : ∀ j : Fin n, s.R (102 + i * n + j) = A i j)
    (hT : ∀ j : Fin n, s.R (bT m n + i * n + j) = ind T j)
    (h19 : s.R 19 = qold) (hr : s.R (br m n + i) = r0) :
    H (scaleS init) s (fun s' => s'.R (br m n + i) = newr A init i qold r0 T ∧
      (∀ b, ¬ Reg b → b ≠ br m n + i → s'.R b = s.R b) ∧ ∀ y ≤ 30, s'.N y = s.N y)
      (n * 11 + 8) := by
  have l := lay m n
  have eK2 : (K : ℝ) ^ 2 = 256 := by unfold K; norm_num
  unfold scaleS
  refine (H.seq (r2 := n * 8 + 8) (qS_spec i A T s hB c30 hA hT) (fun s1 ⟨v30, F1, N1⟩ => ?_)).mono
    (fun _ h => h) (by omega)
  have hB1 : Base2 m n s1 := hB.congr (fun y hy => N1 y (by omega)) (fun b _ h => F1 b (by omega))
  have G1 : ∀ b, ¬ Reg b → s1.R b = s.R b := fun b hb =>
    F1 b (fun h => hb (by unfold Reg; omega))
  have s2 := amaxS_spec i A T s1 hB1 (by rw [N1 30 (by decide), c30])
    (fun j => by have := cA i j; rw [G1 _ (by unfold Reg; omega), hA])
    (fun j => by rw [G1 _ (by unfold Reg; omega), hT])
  refine (H.seq (r2 := n * 3 + 8) s2 (fun s2' ⟨v43, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have hB2 : Base2 m n s2' := hB1.congr (fun y hy => N2 y (by omega))
    (fun b _ h => F2 b (by omega) (by omega))
  have G2 : ∀ b, ¬ Reg b → s2'.R b = s.R b := fun b hb => by
    rw [F2 b (fun h => hb (by unfold Reg; omega)) (fun h => hb (by unfold Reg; omega)), G1 b hb]
  have w30 : s2'.R 30 = ∑ j ∈ T, A i j ^ 2 := by rw [F2 30 (by omega) (by omega), v30]
  have w10 : s2'.R 10 = 0 := hB2.cst.c0
  have w13 : s2'.R 13 = 256 := hB2.cst.c256
  have N20 : ∀ y ≤ 30, s2'.N y = s.N y := fun y hy => by rw [N2 y (by omega), N1 y (by omega)]
  have j01 : s2'.N 0 < s2'.N 1 := by
    rw [hB2.idx.i0, hB2.idx.i1]; exact Nat.one_pos
  refine (H_when (c := .rlt 10 30) (r := n * 3 + 7) j01 (fun h => ?_) (fun h => ?_)).mono
    (fun _ h => h) (by simp [Cond.cost])
  swap
  · have hq : ¬ 0 < ∑ j ∈ T, A i j ^ 2 := by
      intro x
      apply h
      show s2'.R 10 < s2'.R 30
      rwa [w10, w30]
    refine ⟨?_, fun b hb _ => G2 b hb, N20⟩
    rw [G2 _ (by unfold Reg; omega), hr]
    unfold newr
    rw [if_neg (fun c => hq c.1)]
  have hq : 0 < ∑ j ∈ T, A i j ^ 2 := by
    have : s2'.R 10 < s2'.R 30 := h
    rwa [w10, w30] at this
  refine (H.ite (c := .rlt 13 30) (r := n * 3 + 6) (fun h' => ?_) (fun h' => ?_)).mono
    (fun _ h => h) (by simp [Cond.cost])
  · have hl : K ^ 2 < ∑ j ∈ T, A i j ^ 2 := by
      have : s2'.R 13 < s2'.R 30 := h'
      rwa [w13, w30, ← eK2] at this
    refine H.skip ⟨?_, fun b hb _ => G2 b hb, N20⟩
    rw [G2 _ (by unfold Reg; omega), hr]
    unfold newr
    rw [if_neg (fun c => absurd c.2 (not_le.2 hl))]
  have hm : ∑ j ∈ T, A i j ^ 2 ≤ K ^ 2 := by
    by_contra x
    apply h'
    show s2'.R 13 < s2'.R 30
    rw [w13, w30, ← eK2]
    exact not_le.1 x
  obtain ⟨K0, hK0, k1, k2, k3⟩ := scale_exists A i T hq
  have s3 := dblS_spec (m := m) (n := n) _ (astar A i T) K0 k1 k2 s2' hB2 w30 v43
  have both : H (.seq dblS (chooseS init)) s2' (fun m' =>
      (m'.R (br m n + i) = newr A init i qold r0 T ∧
        (∀ b, ¬ Reg b → b ≠ br m n + i → m'.R b = s.R b) ∧ ∀ y ≤ 30, m'.N y = s.N y) ∧
      m'.N 0 < m'.N 1) (K0 * 3 + 2 + 4) := by
    refine H.seq s3 (fun s3' ⟨u43, F3, N3⟩ => ?_)
    have hB3 : Base2 m n s3' := hB2.congr (fun y hy => N3 y (by omega))
      (fun b _ h => F3 b (by omega) (by omega))
    have G3 : ∀ b, ¬ Reg b → s3'.R b = s.R b := fun b hb => by
      rw [F3 b (fun h => hb (by unfold Reg; omega)) (fun h => hb (by unfold Reg; omega)), G2 b hb]
    have s4 := chooseS_spec (m := m) (n := n) init i qold r0 (scaleCand A i T) s3' hB3
      (by rw [N3 30 (by decide), N20 30 (by decide), c30])
      (by rw [G3 19 (by unfold Reg; omega), h19]) (by rw [u43, k3])
      (by rw [G3 _ (by unfold Reg; omega), hr])
    refine s4.mono (fun s4' ⟨v, F4, N4⟩ => ?_) le_rfl
    have N40 : ∀ y ≤ 30, s4'.N y = s.N y := fun y hy => by
      rw [N4 y (by omega), N3 y (by omega), N20 y hy]
    refine ⟨⟨?_, fun b hb hne => ?_, N40⟩, ?_⟩
    · rw [v]; unfold newr
      rw [if_pos (show 0 < ∑ j ∈ T, A i j ^ 2 ∧ ∑ j ∈ T, A i j ^ 2 ≤ K ^ 2 from ⟨hq, hm⟩)]
    · rw [F4 b (fun h => hb (by unfold Reg; omega)) hne, G3 b hb]
    · rw [N40 0 (by decide), N40 1 (by decide), hB.idx.i0, hB.idx.i1]; exact Nat.one_pos
  exact both.mono (fun _ h => h) (by omega)

/-! ### One row of the cleanup -/

def rowS (init : Bool) : Stmt :=
  .seq qS (.seq (code [.add 19 30 10]) (.seq frzS (.seq domsS (scaleS init))))

def rowCost (n : ℕ) : ℕ := n * 3 + (1 + (n * 5 + (n * (n * 11 + 1) + (n * 11 + 8))))

lemma rowS_spec (init : Bool) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (Fz : Finset (Fin n))
    (i : Fin m) (s : Mem) (hB : Base2 m n s) (c30 : s.N 30 = i) (hin : RowIn A st.x i s.R)
    (hF : ∀ j : Fin n, s.R (bH m n + j) = ind Fz j) (hTC : TC i s.R (st.T i) (st.c i))
    (hr : s.R (br m n + i) = st.r i) :
    H (rowS init) s (fun s' =>
      (let R := domRemove A st.x i
          (st.T i \ Fz, st.c i + ∑ j ∈ st.T i ∩ Fz, A i j * st.x j, st.Dom i);
        TC i s'.R R.1 R.2.1 ∧ s'.R (br m n + i) = newScale A init st R.1 i) ∧
      (∀ b, ¬ Reg b → b ≠ 19 → (∀ j : Fin n, b ≠ bT m n + i * n + j) → b ≠ bc m n + i →
        b ≠ br m n + i → s'.R b = s.R b) ∧ ∀ y ≤ 30, s'.N y = s.N y) (rowCost n) := by
  have l := lay m n
  have hi := i.isLt
  set t0 : Finset (Fin n) × ℝ × Finset (Fin n) :=
    (st.T i \ Fz, st.c i + ∑ j ∈ st.T i ∩ Fz, A i j * st.x j, st.Dom i) with ht0
  unfold rowS rowCost
  refine H.seq (qS_spec i A (st.T i) s hB c30 hin.a hTC.1) (fun s1 ⟨v30, F1, N1⟩ => ?_)
  have G1 : ∀ b, ¬ Reg b → s1.R b = s.R b := fun b hb =>
    F1 b (fun h => hb (by unfold Reg; omega))
  have hB1 : Base2 m n s1 := hB.congr (fun y hy => N1 y (by omega)) (fun b _ h => F1 b (by omega))
  have t1 : H (code [.add 19 30 10]) s1 (fun s2 => s2.R 19 = q A st i ∧
      (∀ b, b ≠ 19 → s2.R b = s1.R b) ∧ ∀ y < 100, s2.N y = s1.N y) 1 := by
    refine H_codeK (c := 50) (by simp [RI.ok]) hB1.idx.i0 hB1.idx.i1 (by simp [cost, RI.cost])
      (by decide) (fun s2 R2 N2 => ⟨?_, fun b hb => ?_, N2⟩)
    · rw [R2]; simp [run, RI.sem, v30, hB1.cst.c0, q]
    · rw [R2]; simp [run, RI.sem, Function.update_of_ne hb]
  refine H.seq t1 (fun s2 ⟨v19, F2, N2⟩ => ?_)
  have G2 : ∀ b, ¬ Reg b → b ≠ 19 → s2.R b = s.R b := fun b hb h19 => by rw [F2 b h19, G1 b hb]
  have hB2 : Base2 m n s2 := hB1.congr (fun y hy => N2 y (by omega))
    (fun b _ h => F2 b (by omega))
  have hin2 : RowIn A st.x i s2.R := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have := cA i j
      rw [G2 _ (by unfold Reg; omega) (by omega), hin.a]
    · have := j.isLt
      rw [G2 _ (by unfold Reg; omega) (by omega), hin.x]
  have hTC2 : TC i s2.R (st.T i) (st.c i) := by
    refine ⟨fun j => ?_, ?_⟩
    · rw [G2 _ (by unfold Reg; omega) (by omega), hTC.1]
    · rw [G2 _ (by unfold Reg; omega) (by omega), hTC.2]
  have N20 : ∀ y ≤ 31, s2.N y = s.N y := fun y hy => by rw [N2 y (by omega), N1 y hy]
  have s3 := frzS_spec i A st.x (st.T i) Fz (st.c i) s2 hB2 (by rw [N20 30 (by decide), c30]) hin2
    (fun j => by
      have := j.isLt
      rw [G2 _ (by unfold Reg; omega) (by omega), hF]) hTC2
  refine H.seq s3 (fun s3' ⟨hTC3, F3, N3⟩ => ?_)
  have cst3 : ∀ b, 10 ≤ b → b < 20 → s3'.R b = s2.R b := fun b h1 h2 =>
    F3 b (by unfold Reg; omega) (fun j => by omega) (by omega)
  have hB3 : Base2 m n s3' := hB2.congr (fun y hy => N3 y (by omega))
    (fun b h1 h2 => cst3 b h1 (by omega))
  have s4 := domsS_spec i A st.x t0 s3' hB3
    (by rw [N3 30 (by decide), N20 30 (by decide), c30]) (hin2.congr F3) hTC3
  refine H.seq s4 (fun s4' ⟨hTC4, F4, N4⟩ => ?_)
  have cst4 : ∀ b, 10 ≤ b → b < 20 → s4'.R b = s3'.R b := fun b h1 h2 =>
    F4 b (by unfold Reg; omega) (fun j => by omega) (by omega)
  have hB4 : Base2 m n s4' := hB3.congr (fun y hy => N4 y (by omega))
    (fun b h1 h2 => cst4 b h1 (by omega))
  set R := domRemove A st.x i t0 with hR
  have FF : RowFr m n i s2.R s4'.R := F3.trans F4
  have s5 := scaleS_spec init A i R.1 (q A st i) (st.r i) s4' hB4
    (by rw [N4 30 (by decide), N3 30 (by decide), N20 30 (by decide), c30])
    (hin2.congr FF).a hTC4.1
    (by rw [cst4 19 (by decide) (by decide), cst3 19 (by decide) (by decide), v19])
    (by
      rw [FF _ (by unfold Reg; omega) (fun j => by
        have := cT i j; omega) (by omega), G2 _ (by unfold Reg; omega) (by omega), hr])
  refine s5.mono (fun s5' ⟨v5, F5, N5⟩ => ⟨⟨⟨fun j => ?_, ?_⟩, ?_⟩, fun b hb h19 hT hc hr' => ?_,
    fun y hy => ?_⟩) le_rfl
  · have := cT i j
    rw [F5 _ (by unfold Reg; omega) (by omega)]; exact hTC4.1 j
  · rw [F5 _ (by unfold Reg; omega) (by omega)]; exact hTC4.2
  · rw [v5]; rfl
  · rw [F5 b hb hr', FF b hb hT hc, G2 b hb h19]
  · rw [N5 y hy, N4 y hy, N3 y (by omega), N20 y (by omega)]

end VecBalPoly.Dev.P23
end

section
set_option autoImplicit false
set_option linter.all false

/-! Cleanup, initialisation, update step, count and rounding on the listing of a state. -/

namespace VecBalPoly.Dev.P23

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P VecBalPoly.Dev.L21 MatMulTimeLP Finset

open Classical
attribute [local irreducible] Ad.val

variable {m n : ℕ}

/-! ### Cleanup -/

def fzBody : Stmt :=
  .seq (code [.load 31 ⟨11, 0, 0, 52⟩, .load 32 ⟨12, 0, 0, 52⟩, .store ⟨17, 0, 0, 52⟩ 10])
    (.ite (.rlt 31 11)
      (.ite (.rlt 12 31) .skip (code [.store ⟨17, 0, 0, 52⟩ 32]))
      (code [.store ⟨17, 0, 0, 52⟩ 32]))

def fzS : Stmt := forN 52 3 fzBody

def vBody : Stmt :=
  code [.load 31 ⟨17, 0, 0, 52⟩, .load 32 ⟨12, 0, 0, 52⟩, .sub 33 32 31, .store ⟨12, 0, 0, 52⟩ 33]

def vS : Stmt := forN 52 3 vBody

def cleanupS (init : Bool) : Stmt := .seq fzS (.seq (forN 30 2 (rowS init)) vS)

def cleanCost (m n : ℕ) : ℕ := n * 2 + (m * rowCost n + n * 1)

lemma fzS_spec (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (s : Mem) (hB : Base2 m n s)
    (hin : Inp3 A st s.R) :
    H fzS s (fun s' => (∀ j : Fin n, s'.R (bH m n + j)
        = ind (st.V.filter (fun j => ¬ |st.x j| < 1)) j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bH m n + j) → s'.R a = s.R a) ∧ ∀ y ≤ 31, s'.N y = s.N y)
      (n * 2) := by
  have l := lay m n
  set Fz := st.V.filter (fun j => ¬ |st.x j| < 1) with hFz
  have main := H_forR (c := 52) (bnd := 3) (K := n) (r := 2) (body := fzBody)
    (fun k R => (∀ j : Fin n, j.val < k → R (bH m n + j) = ind Fz j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bH m n + j) → R a = s.R a))
    (by decide) (by decide) s hB.idx.i0 hB.idx.i1 hB.idx.i3
    ⟨fun j h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk y ⟨J1, J2⟩ hc hN => by
      have g0 : y.N 0 = 0 := by rw [hN 0 (by decide), hB.idx.i0]
      have g1 : y.N 1 = 1 := by rw [hN 1 (by decide), hB.idx.i1]
      have eX : Ad.val ⟨11, 0, 0, 52⟩ y.N = bx m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 11 (by decide), hB.idx.i11]) hc
      have eV : Ad.val ⟨12, 0, 0, 52⟩ y.N = bV m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 12 (by decide), hB.idx.i12]) hc
      have eF : Ad.val ⟨17, 0, 0, 52⟩ y.N = bH m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 17 (by decide), hB.idx.i17]) hc
      set kk : Fin n := ⟨k, hk⟩ with hkk
      have vx : y.R (bx m n + k) = st.x kk := by
        rw [J2 _ (by unfold Reg; omega) (fun j hj => by omega)]; exact hin.x kk
      have vv : y.R (bV m n + k) = vind st kk := by
        rw [J2 _ (by unfold Reg; omega) (fun j hj => by omega)]; exact hin.V kk
      have c10 : y.R 10 = 0 := by rw [J2 10 (by unfold Reg; omega) (fun j _ => by omega), hB.cst.c0]
      have c11 : y.R 11 = 1 := by rw [J2 11 (by unfold Reg; omega) (fun j _ => by omega), hB.cst.c1]
      have c12 : y.R 12 = -1 := by rw [J2 12 (by unfold Reg; omega) (fun j _ => by omega), hB.cst.cm]
      have s1 : H (code [.load 31 ⟨11, 0, 0, 52⟩, .load 32 ⟨12, 0, 0, 52⟩,
          .store ⟨17, 0, 0, 52⟩ 10]) y (fun y1 => y1.R 31 = st.x kk ∧ y1.R 32 = vind st kk ∧
            y1.R (bH m n + k) = 0 ∧
            (∀ a, a ≠ 31 → a ≠ 32 → a ≠ bH m n + k → y1.R a = y.R a) ∧
            ∀ z < 100, y1.N z = y.N z) 0 := by
        refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok]) g0 g1 (by simp [cost, RI.cost])
          (by decide) (fun y1 R1 N1 => ?_)
        have e : y1.R = Function.update (Function.update (Function.update y.R 31 (st.x kk)) 32
            (vind st kk)) (bH m n + k) 0 := by
          rw [R1]
          simp only [run, List.foldl, RI.sem, eX, eV, eF, vx]
          rw [Function.update_of_ne (by omega), vv, Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), c10]
        refine ⟨?_, ?_, ?_, fun a a1 a2 a3 => ?_, N1⟩
        · rw [e, Function.update_of_ne (by omega), Function.update_of_ne (by decide),
            Function.update_self]
        · rw [e, Function.update_of_ne (by omega), Function.update_self]
        · rw [e, Function.update_self]
        · rw [e, Function.update_of_ne a3, Function.update_of_ne a2, Function.update_of_ne a1]
      unfold fzBody
      refine (H.seq (r2 := 2) s1 (fun y1 ⟨v31, v32, vf, F1, N1⟩ => ?_)).mono (fun _ h => h) le_rfl
      have j01 : y1.N 0 < y1.N 1 := by
        rw [N1 0 (by decide), N1 1 (by decide), g0, g1]; exact Nat.one_pos
      have y11 : y1.R 11 = 1 := by rw [F1 11 (by decide) (by decide) (by omega), c11]
      have y12 : y1.R 12 = -1 := by rw [F1 12 (by decide) (by decide) (by omega), c12]
      have fin : ∀ y2 : Mem, y2.R (bH m n + k) = ind Fz kk →
          (∀ a, a ≠ bH m n + k → y2.R a = y1.R a) → (∀ z < 100, y2.N z = y1.N z) →
          ((∀ j : Fin n, j.val < k + 1 → y2.R (bH m n + j) = ind Fz j) ∧
            (∀ a, ¬ Reg a → (∀ j < n, a ≠ bH m n + j) → y2.R a = s.R a)) ∧
            ∀ z ≤ 52, y2.N z = y.N z := by
        intro y2 v F N2
        refine ⟨⟨fun j hj => ?_, fun a ha hne => ?_⟩, fun z hz => by
          rw [N2 z (by omega), N1 z (by omega)]⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
          · have := j.isLt
            rw [F _ (by omega), F1 _ (by omega) (by omega) (by omega)]
            exact J1 j h
          · have e : j = kk := Fin.ext h
            rw [e]; exact v
        · have := hne k hk
          unfold Reg at ha
          rw [F a this, F1 a (by omega) (by omega) this]
          exact J2 a (fun h => ha h) hne
      have store : ∀ y1' : Mem, y1'.R = y1.R → (∀ z < 100, y1'.N z = y1.N z) →
          (¬ |st.x kk| < 1) →
          H (code [.store ⟨17, 0, 0, 52⟩ 32]) y1' (fun y2 => y2.R (bH m n + k) = ind Fz kk ∧
            (∀ a, a ≠ bH m n + k → y2.R a = y1.R a) ∧ ∀ z < 100, y2.N z = y1.N z) 0 := by
        intro y1' eR eN hbig
        have eF' : Ad.val ⟨17, 0, 0, 52⟩ y1'.N = bH m n + k := by
          rw [Ad_val_congr _ (by simp [Ad.ok]) y.N y1'.N (fun z hz => by
            rw [eN z hz, N1 z hz]), eF]
        refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok])
          (by rw [eN 0 (by decide), N1 0 (by decide), g0])
          (by rw [eN 1 (by decide), N1 1 (by decide), g1]) (by simp [cost, RI.cost]) (by decide)
          (fun y2 R2 N2 => ⟨?_, fun a ha => ?_, fun z hz => by rw [N2 z hz, eN z hz]⟩)
        · rw [R2]
          simp only [run, List.foldl, RI.sem, eF', Function.update_self, eR, v32]
          simp [vind, ind, hFz, not_lt.1 hbig]
        · rw [R2]
          simp only [run, List.foldl, RI.sem, eF', Function.update_of_ne ha, eR]
      have keep : |st.x kk| < 1 → y1.R (bH m n + k) = ind Fz kk := by
        intro h
        rw [vf]; simp [ind, hFz, h]
      have both : H (.ite (.rlt 31 11)
          (.ite (.rlt 12 31) .skip (code [.store ⟨17, 0, 0, 52⟩ 32]))
          (code [.store ⟨17, 0, 0, 52⟩ 32])) y1 (fun y2 => y2.R (bH m n + k) = ind Fz kk ∧
            (∀ a, a ≠ bH m n + k → y2.R a = y1.R a) ∧ ∀ z < 100, y2.N z = y1.N z) 2 := by
        refine (H.ite (c := .rlt 31 11) (r := 1) (fun h => ?_) (fun h => ?_)).mono
          (fun _ h => h) (by simp [Cond.cost])
        · have hx1 : st.x kk < 1 := by
            have : y1.R 31 < y1.R 11 := h
            rwa [v31, y11] at this
          refine (H.ite (c := .rlt 12 31) (r := 0) (fun h' => ?_) (fun h' => ?_)).mono
            (fun _ h => h) (by simp [Cond.cost])
          · have : -1 < st.x kk := by
              have : y1.R 12 < y1.R 31 := h'
              rwa [y12, v31] at this
            exact H.skip ⟨keep (abs_lt.2 ⟨this, hx1⟩), fun _ _ => rfl, fun _ _ => rfl⟩
          · have hh : ¬ -1 < st.x kk := by
              intro x
              apply h'
              show y1.R 12 < y1.R 31
              rwa [y12, v31]
            refine (store y1 rfl (fun _ _ => rfl) (fun c => hh (abs_lt.1 c).1)).mono
              (fun y2 h2 => ⟨h2, ?_⟩) le_rfl
            rw [h2.2.2 0 (by decide), h2.2.2 1 (by decide), N1 0 (by decide), N1 1 (by decide),
              g0, g1]
            exact Nat.one_pos
        · have hx1 : ¬ st.x kk < 1 := by
            intro x
            apply h
            show y1.R 31 < y1.R 11
            rwa [v31, y11]
          refine (store y1 rfl (fun _ _ => rfl) (fun c => hx1 (abs_lt.1 c).2)).mono
            (fun y2 h2 => ⟨h2, ?_⟩) (by omega)
          rw [h2.2.2 0 (by decide), h2.2.2 1 (by decide), N1 0 (by decide), N1 1 (by decide),
            g0, g1]
          exact Nat.one_pos
      exact both.mono (fun y2 h2 => fin y2 h2.1 h2.2.1 h2.2.2) le_rfl)
  exact main.mono (fun s' ⟨⟨a, b⟩, N'⟩ => ⟨fun j => a j j.isLt, b, fun y hy => N' y (by omega)⟩)
    le_rfl

lemma vS_spec (V Fz : Finset (Fin n)) (hsub : Fz ⊆ V) (s : Mem) (hB : Base2 m n s)
    (hV : ∀ j : Fin n, s.R (bV m n + j) = ind V j) (hF : ∀ j : Fin n, s.R (bH m n + j) = ind Fz j) :
    H vS s (fun s' => (∀ j : Fin n, s'.R (bV m n + j) = ind (V \ Fz) j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bV m n + j) → s'.R a = s.R a) ∧ ∀ y ≤ 31, s'.N y = s.N y)
      (n * 1) := by
  have l := lay m n
  have main := H_forR (c := 52) (bnd := 3) (K := n) (r := 1) (body := vBody)
    (fun k R => (∀ j : Fin n, R (bV m n + j) = if j.val < k then ind (V \ Fz) j else ind V j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bV m n + j) → R a = s.R a))
    (by decide) (by decide) s hB.idx.i0 hB.idx.i1 hB.idx.i3
    ⟨fun j => by rw [if_neg (Nat.not_lt_zero _)]; exact hV j, fun _ _ _ => rfl⟩
    (fun k hk y ⟨J1, J2⟩ hc hN => by
      have g0 : y.N 0 = 0 := by rw [hN 0 (by decide), hB.idx.i0]
      have g1 : y.N 1 = 1 := by rw [hN 1 (by decide), hB.idx.i1]
      have eV : Ad.val ⟨12, 0, 0, 52⟩ y.N = bV m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 12 (by decide), hB.idx.i12]) hc
      have eF : Ad.val ⟨17, 0, 0, 52⟩ y.N = bH m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 17 (by decide), hB.idx.i17]) hc
      set kk : Fin n := ⟨k, hk⟩ with hkk
      have vv : y.R (bV m n + k) = ind V kk := by
        have := J1 kk
        rwa [if_neg (lt_irrefl k)] at this
      have vf : y.R (bH m n + k) = ind Fz kk := by
        rw [J2 _ (by unfold Reg; omega) (fun j hj => by omega)]; exact hF kk
      refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok]) g0 g1 (by simp [cost, RI.cost])
        (by decide) (fun y' R' N' => ⟨?_, fun z hz => N' z (by omega)⟩)
      have e : y'.R = Function.update (Function.update (Function.update (Function.update y.R 31
          (ind Fz kk)) 32 (ind V kk)) 33 (ind V kk - ind Fz kk)) (bV m n + k)
          (ind V kk - ind Fz kk) := by
        rw [R']
        simp only [run, List.foldl, RI.sem, eV, eF, vf]
        rw [Function.update_of_ne (show bV m n + k ≠ 31 by omega), vv]
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      refine ⟨fun j => ?_, fun a ha hne => ?_⟩
      · have hj := j.isLt
        rw [e]
        by_cases h : j.val = k
        · have e' : j = kk := Fin.ext h
          rw [if_pos (by omega), show bV m n + j.val = bV m n + k by omega, Function.update_self,
            e']
          unfold ind
          by_cases a : kk ∈ Fz
          · simp [a, hsub a]
          · simp [a]
        · simp (disch := omega) only [Function.update_of_ne]
          rw [J1 j]
          by_cases hlt : j.val < k
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      · have := hne k hk
        unfold Reg at ha
        rw [e]
        simp (disch := omega) only [Function.update_of_ne]
        exact J2 a (fun h => ha h) hne)
  exact main.mono (fun s' ⟨⟨a, b⟩, N'⟩ => ⟨fun j => by rw [a j, if_pos j.isLt], b,
    fun y hy => N' y (by omega)⟩) le_rfl

/-- The registers and the constants survive a cleanup. -/
lemma cleanupS_spec (init : Bool) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (s : Mem)
    (hB : Base2 m n s) (hin : Inp3 A st s.R) :
    H (cleanupS init) s (fun s' => Inp3 A (cleanup A init st) s'.R ∧ Base2 m n s' ∧
      s'.R 100 = s.R 100 ∧ s'.R 101 = s.R 101 ∧ ∀ y < 30, s'.N y = s.N y) (cleanCost m n) := by
  have l := lay m n
  set Fz := st.V.filter (fun j => ¬ |st.x j| < 1) with hFz
  unfold cleanupS cleanCost
  refine H.seq (fzS_spec A st s hB hin) (fun s1 ⟨f1, F1, N1⟩ => ?_)
  have hB1 : Base2 m n s1 := hB.congr (fun y hy => N1 y (by omega))
    (fun a h1 h2 => F1 a (by unfold Reg; omega) (fun j _ => by omega))
  set s0 : Fin m → Finset (Fin n) × ℝ × Finset (Fin n) := fun i =>
    (st.T i \ Fz, st.c i + ∑ j ∈ st.T i ∩ Fz, A i j * st.x j, st.Dom i) with hs0
  set Rr : Fin m → Finset (Fin n) × ℝ × Finset (Fin n) := fun i => domRemove A st.x i (s0 i) with hR
  have hTT : ∀ i, (cleanup A init st).T i = (Rr i).1 := fun _ => rfl
  have hcc : ∀ i, (cleanup A init st).c i = (Rr i).2.1 := fun _ => rfl
  have hrr : ∀ i, (cleanup A init st).r i = newScale A init st (Rr i).1 i := fun _ => rfl
  have F1' : ∀ a, 100 ≤ a → a < bg m n → s1.R a = s.R a := fun a h1 h2 =>
    F1 a (by unfold Reg; omega) (fun j _ => by omega)
  have hin1 : Inp3 A st s1.R := by
    refine ⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · have := cA i j
      rw [F1' _ (by omega) (by omega), hin.a]
    · have := j.isLt
      rw [F1' _ (by omega) (by omega), hin.x]
    · have := j.isLt
      rw [F1' _ (by omega) (by omega), hin.V]
    · have := cT i j
      rw [F1' _ (by omega) (by omega), hin.T]
    · have := i.isLt
      rw [F1' _ (by omega) (by omega), hin.c]
    · have := i.isLt
      rw [F1' _ (by omega) (by omega), hin.r]
  -- the rows
  have rows := H.for_ (c := 30) (bnd := 2) (K := m) (r := rowCost n) (body := rowS init)
    (J := fun k y =>
      (∀ i : Fin m, TC i y.R (if i.val < k then (Rr i).1 else st.T i)
        (if i.val < k then (Rr i).2.1 else st.c i)) ∧
      (∀ i : Fin m, y.R (br m n + i)
        = if i.val < k then newScale A init st (Rr i).1 i else st.r i) ∧
      (∀ a, ¬ Reg a → a ≠ 19 → ¬ (bT m n ≤ a ∧ a < br m n + m) → y.R a = s1.R a) ∧
      (∀ a, 10 ≤ a → a < 15 → y.R a = s1.R a))
    (by decide) (by decide) s1 hB1.idx.i0 hB1.idx.i1 hB1.idx.i2
    (fun _ _ _ h => h)
    ⟨fun i => by
        rw [if_neg (Nat.not_lt_zero _), if_neg (Nat.not_lt_zero _)]
        exact ⟨fun j => hin1.T i j, hin1.c i⟩,
      fun i => by rw [if_neg (Nat.not_lt_zero _)]; exact hin1.r i,
      fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    (fun k hk y ⟨J1, J2, J3, J4⟩ hc hN => by
      set i : Fin m := ⟨k, hk⟩ with hi
      have hBy : Base2 m n y := hB1.congr (fun z hz => hN z (by omega)) J4
      have keep : ∀ a, 100 ≤ a → a < bT m n → y.R a = s1.R a := fun a h1 h2 =>
        J3 a (by unfold Reg; omega) (by omega) (by omega)
      have hin' : RowIn A st.x i y.R := by
        refine ⟨fun j => ?_, fun j => ?_⟩
        · have := cA i j
          rw [keep _ (by omega) (by omega), hin1.a]
        · have := j.isLt
          rw [keep _ (by omega) (by omega), hin1.x]
      have hF' : ∀ j : Fin n, y.R (bH m n + j) = ind Fz j := fun j => by
        have := j.isLt
        rw [J3 _ (by unfold Reg; omega) (by omega) (by omega), f1]
      have hTC : TC i y.R (st.T i) (st.c i) := by
        have := J1 i
        rwa [if_neg (lt_irrefl k), if_neg (lt_irrefl k)] at this
      have hr : y.R (br m n + i) = st.r i := by
        have := J2 i
        rwa [if_neg (lt_irrefl k)] at this
      refine (rowS_spec init A st Fz i y hBy hc hin' hF' hTC hr).mono
        (fun y' ⟨⟨a, b⟩, F, N⟩ => ?_) le_rfl
      refine ⟨⟨fun i' => ?_, fun i' => ?_, fun z hz h19 hne => ?_, fun z h1 h2 => ?_⟩, N⟩
      · have hi' := i'.isLt
        by_cases e : i' = i
        · rw [e]
          have : i.val < k + 1 := Nat.lt_succ_self _
          rw [if_pos this, if_pos this]
          exact a
        · have ne : i'.val ≠ k := fun h => e (Fin.ext h)
          have eq1 : (i'.val < k + 1) = (i'.val < k) := by
            apply propext; omega
          simp only [eq1]
          have old := J1 i'
          refine ⟨fun j => ?_, ?_⟩
          · have bj := cT i' j
            have bs' := bases m n
            rw [F _ (by unfold Reg; omega) (by omega) (fun j' h => ?_) (by omega) (by omega)]
            · exact old.1 j
            · exact ne (cell_inj' j.isLt j'.isLt (show i'.val * n + j.val = i.val * n + j'.val
                by omega)).1
          · rw [F _ (by unfold Reg; omega) (by omega) (fun j' h => ?_)
              (show bc m n + i'.val ≠ bc m n + i.val by
                have : i.val = k := rfl
                omega) (by have := i.isLt; omega)]
            · exact old.2
            · have := cT i j'; omega
      · have hi' := i'.isLt
        by_cases e : i' = i
        · rw [e, if_pos (show i.val < k + 1 from Nat.lt_succ_self _)]
          exact b
        · have ne : i'.val ≠ k := fun h => e (Fin.ext h)
          have eq1 : (i'.val < k + 1) = (i'.val < k) := by
            apply propext; omega
          simp only [eq1]
          have := i.isLt
          rw [F _ (by unfold Reg; omega) (by omega) (fun j' h => by
              have := cT i j'; omega) (by omega)
            (show br m n + i'.val ≠ br m n + i.val by
              have : i.val = k := rfl
              omega)]
          exact J2 i'
      · have := i.isLt
        rw [F z hz h19 (fun j h => by
          have := cT i j; omega) (by omega) (by omega)]
        exact J3 z hz h19 hne
      · rw [F z (by unfold Reg; omega) (by omega) (fun j => by omega) (by omega) (by omega),
          J4 z h1 h2])
  refine H.seq rows (fun s2 ⟨⟨R1, R2, R3, R4⟩, N2⟩ => ?_)
  have hB2 : Base2 m n s2 := hB1.congr (fun y hy => N2 y (by omega)) R4
  have keep2 : ∀ a, 100 ≤ a → a < bT m n → s2.R a = s1.R a := fun a h1 h2 =>
    R3 a (by unfold Reg; omega) (by omega) (by omega)
  have v := vS_spec st.V Fz (filter_subset _ _) s2 hB2
    (fun j => by
      have := j.isLt
      rw [keep2 _ (by omega) (by omega), hin1.V]; rfl)
    (fun j => by
      have := j.isLt
      rw [R3 _ (by unfold Reg; omega) (by omega) (by omega), f1])
  refine v.mono (fun s3 ⟨V3, F3, N3⟩ => ?_) le_rfl
  have G3 : ∀ a, ¬ Reg a → (a < bV m n ∨ bT m n ≤ a) → s3.R a = s2.R a := fun a ha h =>
    F3 a ha (fun j _ => by omega)
  refine ⟨?_, hB2.congr (fun y hy => N3 y (by omega))
    (fun a h1 h2 => G3 a (by unfold Reg; omega) (by omega)), ?_, ?_, fun y hy => by
      rw [N3 y (by omega), N2 y hy, N1 y (by omega)]⟩
  · refine ⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · have := cA i j
      rw [G3 _ (by unfold Reg; omega) (by omega), keep2 _ (by omega) (by omega), hin1.a]
    · have := j.isLt
      rw [G3 _ (by unfold Reg; omega) (by omega), keep2 _ (by omega) (by omega), hin1.x]
      rfl
    · rw [V3]; rfl
    · have := cT i j
      have h := (R1 i).1 j
      rw [if_pos i.isLt] at h
      rw [G3 _ (by unfold Reg; omega) (by omega), h, hTT]; rfl
    · have := i.isLt
      have h := (R1 i).2
      simp only [if_pos i.isLt] at h
      exact (G3 (bc m n + i) (by unfold Reg; omega) (Or.inr (by omega))).trans h
    · have := i.isLt
      have h := R2 i
      rw [if_pos i.isLt] at h
      rw [G3 _ (by unfold Reg; omega) (by omega), h, hrr]
  · rw [G3 100 (by unfold Reg; omega) (by omega),
      R3 100 (by unfold Reg; omega) (by omega) (by omega), F1 100 (by unfold Reg; omega)
      (fun j _ => by omega)]
  · rw [G3 101 (by unfold Reg; omega) (by omega),
      R3 101 (by unfold Reg; omega) (by omega) (by omega), F1 101 (by unfold Reg; omega)
      (fun j _ => by omega)]

/-! ### Count of the active columns -/

def cntBody : Stmt :=
  .seq (code [.load 31 ⟨12, 0, 0, 52⟩]) (.ite (.rlt 10 31) (.op (.nadd 60 60 1)) .skip)

def countS : Stmt := .seq (.op (.nconst 60 0)) (forN 52 3 cntBody)

lemma countS_spec (V : Finset (Fin n)) (s : Mem) (hB : Base2 m n s)
    (hV : ∀ j : Fin n, s.R (bV m n + j) = ind V j) :
    H countS s (fun s' => s'.N 60 = V.card ∧ (∀ a, ¬ Reg a → s'.R a = s.R a) ∧
      ∀ y < 30, s'.N y = s.N y) n := by
  have lb : 102 ≤ bx m n ∧ bx m n + n ≤ bV m n ∧ bV m n + n ≤ bg m n ∧ bx m n + n ≤ bg m n := by
    have l := lay m n
    omega
  obtain ⟨l1, l2, l3, l4⟩ := lb
  set s0 : Mem := s.setN 60 0 with hs0
  have t0 : H (.op (.nconst 60 0)) s (fun y => y = s0) 0 := H_op (le_refl _) rfl
  have N0 : ∀ y, y ≠ 60 → s0.N y = s.N y := fun y hy => by
    simp only [hs0, Mem.setN]; exact Function.update_of_ne hy _ _
  unfold countS
  refine (H.seq (r2 := n * 1) t0 (fun y hy => ?_)).mono (fun _ h => h) (by omega)
  rw [hy]
  set f : ℕ → ℕ := fun j => if h : j < n then (if (⟨j, h⟩ : Fin n) ∈ V then 1 else 0) else 0 with hf
  have main := H.for_ (c := 52) (bnd := 3) (K := n) (r := 1) (body := cntBody)
    (J := fun k y => y.N 60 = ∑ j ∈ range k, f j ∧ ∀ a, ¬ Reg a → y.R a = s.R a)
    (by decide) (by decide) s0 (by rw [N0 0 (by decide), hB.idx.i0])
    (by rw [N0 1 (by decide), hB.idx.i1]) (by rw [N0 3 (by decide), hB.idx.i3])
    (fun k y v ⟨a, b⟩ => ⟨by
      simp only [Mem.setN]; rw [Function.update_of_ne (by decide)]; exact a, b⟩)
    ⟨by simp [hs0, Mem.setN], fun _ _ => rfl⟩
    (fun k hk y ⟨J1, J2⟩ hc hN => by
      have g0 : y.N 0 = 0 := by rw [hN 0 (by decide), N0 0 (by decide), hB.idx.i0]
      have g1 : y.N 1 = 1 := by rw [hN 1 (by decide), N0 1 (by decide), hB.idx.i1]
      have eV : Ad.val ⟨12, 0, 0, 52⟩ y.N = bV m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 12 (by decide), N0 12 (by decide), hB.idx.i12]) hc
      set kk : Fin n := ⟨k, hk⟩ with hkk
      have vv : y.R (bV m n + k) = ind V kk := by
        rw [J2 _ (by unfold Reg; omega)]; exact hV kk
      have t1 : H (code [.load 31 ⟨12, 0, 0, 52⟩]) y (fun y1 => y1.R 31 = ind V kk ∧
          (∀ a, a ≠ 31 → y1.R a = y.R a) ∧ ∀ z < 100, y1.N z = y.N z) 0 := by
        refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok]) g0 g1 (by simp [cost, RI.cost])
          (by decide) (fun y1 R1 N1 => ⟨?_, fun a ha => ?_, N1⟩)
        · rw [R1]; simp [run, RI.sem, eV, vv]
        · rw [R1]; simp [run, RI.sem, Function.update_of_ne ha]
      unfold cntBody
      refine (H.seq (r2 := 1) t1 (fun y1 ⟨v31, F1, N1⟩ => ?_)).mono (fun _ h => h) le_rfl
      have j01 : y1.N 0 < y1.N 1 := by
        rw [N1 0 (by decide), N1 1 (by decide), g0, g1]; exact Nat.one_pos
      have y10 : y1.R 10 = 0 := by rw [F1 10 (by decide), J2 10 (by unfold Reg; omega), hB.cst.c0]
      have G : ∀ a, ¬ Reg a → y1.R a = s.R a := fun a ha => by
        rw [F1 a (fun h => ha (by unfold Reg; omega)), J2 a ha]
      have e60 : y1.N 60 = ∑ j ∈ range k, f j := by rw [N1 60 (by decide), J1]
      have fk : f k = if kk ∈ V then 1 else 0 := by simp only [hf, dif_pos hk, ← hkk]
      refine (H_when (c := .rlt 10 31) (r := 0) j01 (fun h => ?_) (fun h => ?_)).mono
        (fun _ h => h) (by simp [Cond.cost])
      · have hm : kk ∈ V := by
          have : y1.R 10 < y1.R 31 := h
          rw [y10, v31] at this
          by_contra c
          simp [ind, c] at this
        refine H_op (le_refl _) ?_
        have v1 : y1.N 1 = 1 := by rw [N1 1 (by decide), g1]
        refine ⟨⟨?_, G⟩, fun z hz => ?_⟩
        · simp only [Op.eff, Function.update_self]
          rw [e60, v1, sum_range_succ, fk, if_pos hm]
        · simp only [Op.eff]
          rw [Function.update_of_ne (by omega), N1 z (by omega)]
      · have hm : kk ∉ V := by
          intro c
          apply h
          show y1.R 10 < y1.R 31
          rw [y10, v31]; simp [ind, c]
        exact ⟨⟨by rw [e60, sum_range_succ, fk, if_neg hm, add_zero], G⟩,
          fun z hz => N1 z (by omega)⟩)
  refine main.mono (fun y ⟨⟨a, b⟩, N'⟩ => ⟨?_, b, fun z hz => by
    rw [N' z (by omega), N0 z (by omega)]⟩) le_rfl
  rw [a, ← Fin.sum_univ_eq_sum_range f n]
  have e : ∀ j : Fin n, f j = if j ∈ V then 1 else 0 := fun j => by
    simp only [hf, dif_pos j.isLt, Fin.eta]
  rw [sum_congr rfl (fun j _ => e j), sum_ite_mem, univ_inter, card_eq_sum_ones]

/-! ### Rounding -/

def rndBody : Stmt :=
  .seq (code [.load 31 ⟨11, 0, 0, 52⟩])
    (.ite (.rlt 31 10) (code [.store ⟨16, 0, 0, 52⟩ 12]) (code [.store ⟨16, 0, 0, 52⟩ 11]))

def roundS : Stmt := forN 52 3 rndBody

lemma roundS_spec (x : Fin n → ℝ) (s : Mem) (hB : Base2 m n s)
    (hx : ∀ j : Fin n, s.R (bx m n + j) = x j) :
    H roundS s (fun s' => (∀ j : Fin n, s'.R (bg m n + j) = if 0 ≤ x j then 1 else -1) ∧
      ∀ y < 30, s'.N y = s.N y) (n * 1) := by
  have lb : 102 ≤ bx m n ∧ bx m n + n ≤ bV m n ∧ bV m n + n ≤ bg m n ∧ bx m n + n ≤ bg m n := by
    have l := lay m n
    omega
  obtain ⟨l1, l2, l3, l4⟩ := lb
  have main := H_forR (c := 52) (bnd := 3) (K := n) (r := 1) (body := rndBody)
    (fun k R => (∀ j : Fin n, j.val < k → R (bg m n + j) = if 0 ≤ x j then 1 else -1) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bg m n + j) → R a = s.R a))
    (by decide) (by decide) s hB.idx.i0 hB.idx.i1 hB.idx.i3
    ⟨fun j h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk y ⟨J1, J2⟩ hc hN => by
      have g0 : y.N 0 = 0 := by rw [hN 0 (by decide), hB.idx.i0]
      have g1 : y.N 1 = 1 := by rw [hN 1 (by decide), hB.idx.i1]
      have eX : Ad.val ⟨11, 0, 0, 52⟩ y.N = bx m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 11 (by decide), hB.idx.i11]) hc
      have eG : Ad.val ⟨16, 0, 0, 52⟩ y.N = bg m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 16 (by decide), hB.idx.i16]) hc
      set kk : Fin n := ⟨k, hk⟩ with hkk
      have vx : y.R (bx m n + k) = x kk := by
        rw [J2 _ (by unfold Reg; omega) (fun j hj => by omega)]; exact hx kk
      have t1 : H (code [.load 31 ⟨11, 0, 0, 52⟩]) y (fun y1 => y1.R 31 = x kk ∧
          (∀ a, a ≠ 31 → y1.R a = y.R a) ∧ ∀ z < 100, y1.N z = y.N z) 0 := by
        refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok]) g0 g1 (by simp [cost, RI.cost])
          (by decide) (fun y1 R1 N1 => ⟨?_, fun a ha => ?_, N1⟩)
        · rw [R1]; simp [run, RI.sem, eX, vx]
        · rw [R1]; simp [run, RI.sem, Function.update_of_ne ha]
      unfold rndBody
      refine (H.seq (r2 := 1) t1 (fun y1 ⟨v31, F1, N1⟩ => ?_)).mono (fun _ h => h) le_rfl
      have eG1 : Ad.val ⟨16, 0, 0, 52⟩ y1.N = bg m n + k := by
        rw [Ad_val_congr _ (by simp [Ad.ok]) y.N y1.N N1, eG]
      have y10 : y1.R 10 = 0 := by
        rw [F1 10 (by decide), J2 10 (by unfold Reg; omega) (fun j _ => by omega), hB.cst.c0]
      have y11 : y1.R 11 = 1 := by
        rw [F1 11 (by decide), J2 11 (by unfold Reg; omega) (fun j _ => by omega), hB.cst.c1]
      have y12 : y1.R 12 = -1 := by
        rw [F1 12 (by decide), J2 12 (by unfold Reg; omega) (fun j _ => by omega), hB.cst.cm]
      have st : ∀ (src : ℕ) (v : ℝ), y1.R src = v → v = (if 0 ≤ x kk then 1 else -1) →
          H (code [.store ⟨16, 0, 0, 52⟩ src]) y1 (fun y2 =>
            (((∀ j : Fin n, j.val < k + 1 → y2.R (bg m n + j) = if 0 ≤ x j then 1 else -1) ∧
              (∀ a, ¬ Reg a → (∀ j < n, a ≠ bg m n + j) → y2.R a = s.R a)) ∧
              ∀ z ≤ 52, y2.N z = y.N z)) 0 := by
        intro src v hv he
        refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok]) (by rw [N1 0 (by decide), g0])
          (by rw [N1 1 (by decide), g1]) (by simp [cost, RI.cost]) (by decide)
          (fun y2 R2 N2 => ⟨⟨fun j hj => ?_, fun a ha hne => ?_⟩,
            fun z hz => by rw [N2 z (by omega), N1 z (by omega)]⟩)
        · rw [R2]
          simp only [run, List.foldl, RI.sem, eG1, hv]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
          · have := j.isLt
            rw [Function.update_of_ne (by omega), F1 _ (by omega)]
            exact J1 j h
          · have e : j = kk := Fin.ext h
            rw [e, show bg m n + kk.val = bg m n + k from rfl, Function.update_self, he]
        · have := hne k hk
          unfold Reg at ha
          rw [R2]
          simp only [run, List.foldl, RI.sem, eG1]
          rw [Function.update_of_ne this, F1 a (by omega)]
          exact J2 a (fun h => ha h) hne
      have jmp : ∀ y2 : Mem, (∀ z ≤ 52, y2.N z = y.N z) → y2.N 0 < y2.N 1 := fun y2 h => by
        rw [h 0 (by decide), h 1 (by decide), g0, g1]; exact Nat.one_pos
      refine (H.ite (c := .rlt 31 10) (r := 0) (fun h => ?_) (fun h => ?_)).mono
        (fun _ h => h) (by simp [Cond.cost])
      · have hneg : ¬ 0 ≤ x kk := by
          have : y1.R 31 < y1.R 10 := h
          rw [v31, y10] at this
          exact not_le.2 this
        exact st 12 (-1) y12 (by rw [if_neg hneg])
      · have hpos : 0 ≤ x kk := by
          refine not_lt.1 (fun c => h ?_)
          show y1.R 31 < y1.R 10
          rwa [v31, y10]
        exact (st 11 1 y11 (by rw [if_pos hpos])).mono (fun y2 h2 => ⟨h2, jmp y2 h2.2⟩) le_rfl)
  exact main.mono (fun s' ⟨⟨a, _⟩, N'⟩ => ⟨fun j => a j j.isLt, fun y hy => N' y (by omega)⟩) le_rfl

/-! ### The update step -/

def candS : Stmt :=
  .ite (.rlt 10 50)
    (.ite (.rlt 36 51) (.seq (code [.add 51 36 10]) (.op (.nadd 53 52 0))) .skip)
    (.seq (code [.add 51 36 10, .add 50 11 10]) (.op (.nadd 53 52 0)))

def ratioS : Stmt :=
  .seq (code [.load 34 ⟨11, 0, 0, 52⟩])
    (.seq (.ite (.rlt 34 10) (code [.sub 34 10 34]) .skip)
      (.seq (code [.sub 35 11 34, .div 36 35 33]) candS))

def minBody : Stmt :=
  .seq (code [.load 31 ⟨12, 0, 0, 52⟩, .load 32 ⟨16, 0, 0, 52⟩])
    (.ite (.rlt 10 31)
      (.seq (code [.add 33 32 10])
        (.seq (.ite (.rlt 33 10) (code [.sub 33 10 33]) .skip)
          (.ite (.rlt 10 33) ratioS .skip)))
      .skip)

def minS : Stmt := .seq (code [.const 50 0, .const 51 0]) (forN 52 3 minBody)

/-- The ratio of column `j`. -/
noncomputable def rat (st : St m n) (h : Fin n → ℝ) (j : Fin n) : ℝ := (1 - |st.x j|) / |h j|

/-- State of the minimum search after the columns `< k`. -/
structure MinSt (st : St m n) (h : Fin n → ℝ) (k : ℕ) (s : Mem) : Prop where
  none : (∀ j ∈ st.V, h j ≠ 0 → ¬ j.val < k) → s.R 50 = 0
  some : (∃ j ∈ st.V, h j ≠ 0 ∧ j.val < k) → s.R 50 = 1 ∧ ∃ j0 : Fin n, j0 ∈ st.V ∧ h j0 ≠ 0 ∧
    j0.val < k ∧ s.N 53 = j0.val ∧ s.R 51 = rat st h j0 ∧
    (∀ j ∈ st.V, h j ≠ 0 → j.val < k → rat st h j0 ≤ rat st h j) ∧
    (∀ j ∈ st.V, h j ≠ 0 → j.val < j0.val → rat st h j0 < rat st h j)

lemma absS_spec (r : ℕ) (hr : r = 33 ∨ r = 34) (v : ℝ) (s : Mem) (hv : s.R r = v)
    (h10 : s.R 10 = 0) (g0 : s.N 0 = 0) (g1 : s.N 1 = 1) :
    H (.ite (.rlt r 10) (code [.sub r 10 r]) .skip) s (fun s' => s'.R r = |v| ∧
      (∀ a, a ≠ r → s'.R a = s.R a) ∧ ∀ z < 100, s'.N z = s.N z) 2 := by
  have j01 : s.N 0 < s.N 1 := by rw [g0, g1]; exact Nat.one_pos
  refine (H_when (c := .rlt r 10) (r := 1) j01 (fun h => ?_) (fun h => ?_)).mono
    (fun _ h => h) (by simp [Cond.cost])
  · have hneg : v < 0 := by
      have : s.R r < s.R 10 := h
      rwa [hv, h10] at this
    refine H_codeK (c := 50) (by simp [RI.ok]) g0 g1 (by simp [cost, RI.cost]) (by decide)
      (fun s' R' N' => ⟨?_, fun a ha => ?_, N'⟩)
    · rw [R']; simp [run, RI.sem, hv, h10, abs_of_neg hneg]
    · rw [R']; simp [run, RI.sem, Function.update_of_ne ha]
  · have hnn : 0 ≤ v := by
      have : ¬ s.R r < s.R 10 := h
      rw [hv, h10] at this
      exact not_lt.1 this
    exact ⟨by rw [hv, abs_of_nonneg hnn], fun _ _ => rfl, fun _ _ => rfl⟩

lemma minS_spec (st : St m n) (h : Fin n → ℝ) (s : Mem) (hB : Base2 m n s)
    (hx : ∀ j : Fin n, s.R (bx m n + j) = st.x j)
    (hV : ∀ j : Fin n, s.R (bV m n + j) = ind st.V j) (hh : ∀ j : Fin n, s.R (bg m n + j) = h j) :
    H minS s (fun s' => MinSt st h n s' ∧ (∀ a, ¬ Reg a → s'.R a = s.R a) ∧
      ∀ y < 30, s'.N y = s.N y) (n * 12) := by
  have lb : 102 ≤ bx m n ∧ bx m n + n ≤ bV m n ∧ bV m n + n ≤ bg m n ∧ bx m n + n ≤ bg m n := by
    have l := lay m n
    omega
  obtain ⟨l1, l2, l3, l4⟩ := lb
  have s0 : H (code [.const 50 0, .const 51 0]) s (fun s' => s'.R 50 = 0 ∧
      (∀ a, a ≠ 50 → a ≠ 51 → s'.R a = s.R a) ∧ ∀ y < 100, s'.N y = s.N y) 0 := by
    refine H_codeK (c := 52) (by simp [RI.ok]) hB.idx.i0 hB.idx.i1 (by simp [cost, RI.cost])
      (by decide) (fun s' R' N' => ⟨?_, fun a a1 a2 => ?_, N'⟩)
    · rw [R']; simp [run, RI.sem]
    · rw [R']; simp [run, RI.sem, Function.update_of_ne a1, Function.update_of_ne a2]
  unfold minS
  refine (H.seq (r2 := n * 12) s0 (fun s1 ⟨z50, F0, N0⟩ => ?_)).mono (fun _ h => h) (by omega)
  have main := H.for_ (c := 52) (bnd := 3) (K := n) (r := 12) (body := minBody)
    (J := fun k y => MinSt st h k y ∧ (∀ a, ¬ Reg a → y.R a = s.R a))
    (by decide) (by decide) s1 (by rw [N0 0 (by decide), hB.idx.i0])
    (by rw [N0 1 (by decide), hB.idx.i1]) (by rw [N0 3 (by decide), hB.idx.i3])
    (fun k y v ⟨⟨a, b⟩, c⟩ => ⟨⟨a, fun e => by
      obtain ⟨p, j0, q1, q2, q3, q4, q5⟩ := b e
      refine ⟨p, j0, q1, q2, q3, ?_, q5⟩
      simp only [Mem.setN]; rw [Function.update_of_ne (by decide)]; exact q4⟩, c⟩)
    ⟨⟨fun _ => z50, fun ⟨j, _, _, hj⟩ => absurd hj (Nat.not_lt_zero _)⟩,
      fun a ha => F0 a (fun c => ha (by unfold Reg; omega)) (fun c => ha (by unfold Reg; omega))⟩
    (fun k hk y ⟨J1, J2⟩ hc hN => by
      have g0 : y.N 0 = 0 := by rw [hN 0 (by decide), N0 0 (by decide), hB.idx.i0]
      have g1 : y.N 1 = 1 := by rw [hN 1 (by decide), N0 1 (by decide), hB.idx.i1]
      have eV : Ad.val ⟨12, 0, 0, 52⟩ y.N = bV m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 12 (by decide), N0 12 (by decide), hB.idx.i12]) hc
      have eH : Ad.val ⟨16, 0, 0, 52⟩ y.N = bg m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 16 (by decide), N0 16 (by decide), hB.idx.i16]) hc
      have eX : Ad.val ⟨11, 0, 0, 52⟩ y.N = bx m n + k :=
        ad_vec _ _ _ _ _ g0 (by rw [hN 11 (by decide), N0 11 (by decide), hB.idx.i11]) hc
      set kk : Fin n := ⟨k, hk⟩ with hkk
      have vv : y.R (bV m n + k) = ind st.V kk := by
        rw [J2 _ (by unfold Reg; omega)]; exact hV kk
      have vh : y.R (bg m n + k) = h kk := by
        rw [J2 _ (by unfold Reg; omega)]; exact hh kk
      have c10 : y.R 10 = 0 := by rw [J2 10 (by unfold Reg; omega), hB.cst.c0]
      have c11 : y.R 11 = 1 := by rw [J2 11 (by unfold Reg; omega), hB.cst.c1]
      have t1 : H (code [.load 31 ⟨12, 0, 0, 52⟩, .load 32 ⟨16, 0, 0, 52⟩]) y
          (fun y1 => y1.R 31 = ind st.V kk ∧ y1.R 32 = h kk ∧
            (∀ a, a ≠ 31 → a ≠ 32 → y1.R a = y.R a) ∧ ∀ z < 100, y1.N z = y.N z) 0 := by
        refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok]) g0 g1 (by simp [cost, RI.cost])
          (by decide) (fun y1 R1 N1 => ?_)
        have e : y1.R = Function.update (Function.update y.R 31 (ind st.V kk)) 32 (h kk) := by
          rw [R1]
          simp only [run, List.foldl, RI.sem, eV, eH, vv]
          rw [Function.update_of_ne (by omega), vh]
        refine ⟨?_, ?_, fun a a1 a2 => ?_, N1⟩
        · rw [e, Function.update_of_ne (by decide), Function.update_self]
        · rw [e, Function.update_self]
        · rw [e, Function.update_of_ne a2, Function.update_of_ne a1]
      unfold minBody
      refine (H.seq (r2 := 12) t1 (fun y1 ⟨v31, v32, F1, N1⟩ => ?_)).mono (fun _ h => h) le_rfl
      have y10 : y1.R 10 = 0 := by rw [F1 10 (by decide) (by decide), c10]
      -- columns which do not count leave the state as it is
      have skipk : ∀ y2 : Mem, (kk ∈ st.V → h kk = 0) → (∀ a, ¬ (31 ≤ a ∧ a < 35) → y2.R a = y.R a) →
          (∀ z < 100, y2.N z = y.N z) →
          (MinSt st h (k + 1) y2 ∧ (∀ a, ¬ Reg a → y2.R a = s.R a)) ∧ ∀ z ≤ 52, y2.N z = y.N z := by
        intro y2 hno F N2
        have lt_of : ∀ j ∈ st.V, h j ≠ 0 → j.val < k + 1 → j.val < k := by
          intro j jV jh jlt
          rcases Nat.lt_succ_iff_lt_or_eq.1 jlt with c | c
          · exact c
          · have e : j = kk := Fin.ext c
            rw [e] at jV jh
            exact absurd (hno jV) jh
        refine ⟨⟨⟨fun hn => ?_, fun he => ?_⟩, fun a ha => ?_⟩, fun z hz => N2 z (by omega)⟩
        · rw [F 50 (by omega)]
          exact J1.none (fun j jV jh c => hn j jV jh (by omega))
        · obtain ⟨j, jV, jh, jlt⟩ := he
          obtain ⟨p, j0, q1, q2, q3, q4, q5, q6, q7⟩ := J1.some ⟨j, jV, jh, lt_of j jV jh jlt⟩
          exact ⟨by rw [F 50 (by omega)]; exact p, j0, q1, q2, by omega,
            by rw [N2 53 (by decide)]; exact q4, by rw [F 51 (by omega)]; exact q5,
            fun j' a b c => q6 j' a b (lt_of j' a b c), q7⟩
        · rw [F a (fun c => ha (by unfold Reg; omega))]; exact J2 a ha
      refine (H.ite (c := .rlt 10 31) (r := 11) (fun hc1 => ?_) (fun hc1 => ?_)).mono
        (fun _ h => h) (by simp [Cond.cost])
      swap
      · have hnV : kk ∉ st.V := by
          intro c
          apply hc1
          show y1.R 10 < y1.R 31
          rw [y10, v31]; simp [ind, c]
        refine H.skip ⟨skipk y1 (fun c => absurd c hnV)
          (fun a ha => F1 a (by omega) (by omega)) N1, ?_⟩
        rw [N1 0 (by decide), N1 1 (by decide), g0, g1]; exact Nat.one_pos
      have hV' : kk ∈ st.V := by
        have : y1.R 10 < y1.R 31 := hc1
        rw [y10, v31] at this
        by_contra c
        simp [ind, c] at this
      have t2 : H (code [.add 33 32 10]) y1 (fun y2 => y2.R 33 = h kk ∧
          (∀ a, a ≠ 33 → y2.R a = y1.R a) ∧ ∀ z < 100, y2.N z = y1.N z) 1 := by
        refine H_codeK (c := 50) (by simp [RI.ok]) (by rw [N1 0 (by decide), g0])
          (by rw [N1 1 (by decide), g1]) (by simp [cost, RI.cost]) (by decide)
          (fun y2 R2 N2 => ⟨?_, fun a ha => ?_, N2⟩)
        · rw [R2]; simp [run, RI.sem, v32, y10]
        · rw [R2]; simp [run, RI.sem, Function.update_of_ne ha]
      refine (H.seq (r2 := 10) t2 (fun y2 ⟨v33, F2, N2⟩ => ?_)).mono (fun _ h => h) le_rfl
      have t3 := absS_spec 33 (Or.inl rfl) (h kk) y2 v33
        (by rw [F2 10 (by decide), y10]) (by rw [N2 0 (by decide), N1 0 (by decide), g0])
        (by rw [N2 1 (by decide), N1 1 (by decide), g1])
      refine (H.seq (r2 := 8) t3 (fun y3 ⟨w33, F3, N3⟩ => ?_)).mono (fun _ h => h) le_rfl
      have G3 : ∀ a, ¬ (31 ≤ a ∧ a < 34) → y3.R a = y.R a := fun a ha => by
        rw [F3 a (by omega), F2 a (by omega), F1 a (by omega) (by omega)]
      have N30 : ∀ z < 100, y3.N z = y.N z := fun z hz => by rw [N3 z hz, N2 z hz, N1 z hz]
      have y310 : y3.R 10 = 0 := by rw [G3 10 (by omega), c10]
      have j3 : y3.N 0 < y3.N 1 := by
        rw [N30 0 (by decide), N30 1 (by decide), g0, g1]; exact Nat.one_pos
      refine (H_when (c := .rlt 10 33) (r := 7) j3 (fun hc2 => ?_) (fun hc2 => ?_)).mono
        (fun _ h => h) (by simp [Cond.cost])
      swap
      · have h0 : h kk = 0 := by
          by_contra c
          apply hc2
          show y3.R 10 < y3.R 33
          rw [y310, w33]; exact abs_pos.2 c
        exact skipk y3 (fun _ => h0) (fun a ha => G3 a (by omega)) N30
      have hne : h kk ≠ 0 := by
        have : y3.R 10 < y3.R 33 := hc2
        rw [y310, w33] at this
        exact abs_pos.1 this
      unfold ratioS
      have t4 : H (code [.load 34 ⟨11, 0, 0, 52⟩]) y3 (fun y4 => y4.R 34 = st.x kk ∧
          (∀ a, a ≠ 34 → y4.R a = y3.R a) ∧ ∀ z < 100, y4.N z = y3.N z) 0 := by
        have eX3 : Ad.val ⟨11, 0, 0, 52⟩ y3.N = bx m n + k := by
          rw [Ad_val_congr _ (by simp [Ad.ok]) y.N y3.N N30, eX]
        have vx3 : y3.R (bx m n + k) = st.x kk := by
          rw [G3 _ (by omega), J2 _ (by unfold Reg; omega)]; exact hx kk
        refine H_codeK (c := 52) (by simp [RI.ok, Ad.ok]) (by rw [N30 0 (by decide), g0])
          (by rw [N30 1 (by decide), g1]) (by simp [cost, RI.cost]) (by decide)
          (fun y4 R4 N4 => ⟨?_, fun a ha => ?_, N4⟩)
        · rw [R4]; simp [run, RI.sem, eX3, vx3]
        · rw [R4]; simp [run, RI.sem, Function.update_of_ne ha]
      refine (H.seq (r2 := 7) t4 (fun y4 ⟨v34, F4, N4⟩ => ?_)).mono (fun _ h => h) le_rfl
      have t5 := absS_spec 34 (Or.inr rfl) (st.x kk) y4 v34
        (by rw [F4 10 (by decide), y310]) (by rw [N4 0 (by decide), N30 0 (by decide), g0])
        (by rw [N4 1 (by decide), N30 1 (by decide), g1])
      refine (H.seq (r2 := 5) t5 (fun y5 ⟨w34, F5, N5⟩ => ?_)).mono (fun _ h => h) le_rfl
      have t6 : H (code [.sub 35 11 34, .div 36 35 33]) y5 (fun y6 => y6.R 36 = rat st h kk ∧
          (∀ a, a ≠ 35 → a ≠ 36 → y6.R a = y5.R a) ∧ ∀ z < 100, y6.N z = y5.N z) 2 := by
        have a11 : y5.R 11 = 1 := by
          rw [F5 11 (by decide), F4 11 (by decide), G3 11 (by omega), c11]
        have a33 : y5.R 33 = |h kk| := by rw [F5 33 (by decide), F4 33 (by decide), w33]
        refine H_codeK (c := 50) (by simp [RI.ok]) (by rw [N5 0 (by decide), N4 0 (by decide),
          N30 0 (by decide), g0]) (by rw [N5 1 (by decide), N4 1 (by decide), N30 1 (by decide), g1])
          (by simp [cost, RI.cost]) (by decide)
          (fun y6 R6 N6 => ⟨?_, fun a a1 a2 => ?_, N6⟩)
        · rw [R6]
          simp (disch := omega) only [run, List.foldl, RI.sem, Function.update_self,
            Function.update_of_ne, a11, a33, w34, rat]
        · rw [R6]; simp [run, RI.sem, Function.update_of_ne a1, Function.update_of_ne a2]
      refine (H.seq (r2 := 3) t6 (fun y6 ⟨v36, F6, N6⟩ => ?_)).mono (fun _ h => h) le_rfl
      have G6 : ∀ a, ¬ (31 ≤ a ∧ a < 37) → y6.R a = y.R a := fun a ha => by
        rw [F6 a (by omega) (by omega), F5 a (by omega), F4 a (by omega), G3 a (by omega)]
      have N60 : ∀ z < 100, y6.N z = y.N z := fun z hz => by
        rw [N6 z hz, N5 z hz, N4 z hz, N30 z hz]
      have y610 : y6.R 10 = 0 := by rw [G6 10 (by omega), c10]
      have y650 : y6.R 50 = y.R 50 := G6 50 (by omega)
      have y651 : y6.R 51 = y.R 51 := G6 51 (by omega)
      have j6 : y6.N 0 < y6.N 1 := by
        rw [N60 0 (by decide), N60 1 (by decide), g0, g1]; exact Nat.one_pos
      -- the new minimiser is `kk`
      have newk : ∀ y7 : Mem, y7.R 50 = 1 → y7.R 51 = rat st h kk → y7.N 53 = k →
          (∀ a, ¬ (31 ≤ a ∧ a < 37) → a ≠ 50 → a ≠ 51 → y7.R a = y.R a) →
          (∀ z ≤ 52, y7.N z = y.N z) →
          (∀ j ∈ st.V, h j ≠ 0 → j.val < k → rat st h kk < rat st h j) →
          (MinSt st h (k + 1) y7 ∧ (∀ a, ¬ Reg a → y7.R a = s.R a)) ∧ ∀ z ≤ 52, y7.N z = y.N z := by
        intro y7 e50 e51 e53 F N7 hlt
        refine ⟨⟨⟨fun hn => absurd (Nat.lt_succ_self k) (hn kk hV' hne), fun _ => ?_⟩,
          fun a ha => ?_⟩, N7⟩
        · refine ⟨e50, kk, hV', hne, Nat.lt_succ_self _, e53, e51, fun j jV jh jlt => ?_, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 jlt with c | c
          · exact (hlt j jV jh c).le
          · have e : j = kk := Fin.ext c
            rw [e]
        · rw [F a (fun c => ha (by unfold Reg; omega)) (fun c => ha (by unfold Reg; omega))
            (fun c => ha (by unfold Reg; omega))]
          exact J2 a ha
      unfold candS
      refine (H.ite (c := .rlt 10 50) (r := 2) (fun hc3 => ?_) (fun hc3 => ?_)).mono
        (fun _ h => h) (by simp [Cond.cost])
      · have hex : ∃ j ∈ st.V, h j ≠ 0 ∧ j.val < k := by
          by_contra c
          push Not at c
          have := J1.none (fun j jV jh => not_lt.2 (c j jV jh))
          have x : y6.R 10 < y6.R 50 := hc3
          rw [y610, y650, this] at x
          exact lt_irrefl _ x
        obtain ⟨p, j0, q1, q2, q3, q4, q5, q6, q7⟩ := J1.some hex
        refine (H_when (c := .rlt 36 51) (r := 1) j6 (fun hc4 => ?_) (fun hc4 => ?_)).mono
          (fun _ h => h) (by simp [Cond.cost])
        · have hlt : rat st h kk < rat st h j0 := by
            have x : y6.R 36 < y6.R 51 := hc4
            rwa [v36, y651, q5] at x
          have t7 : H (code [.add 51 36 10]) y6 (fun y7 => y7.R 51 = rat st h kk ∧
              (∀ a, a ≠ 51 → y7.R a = y6.R a) ∧ ∀ z < 100, y7.N z = y6.N z) 1 := by
            refine H_codeK (c := 50) (by simp [RI.ok]) (by rw [N60 0 (by decide), g0])
              (by rw [N60 1 (by decide), g1]) (by simp [cost, RI.cost]) (by decide) ?_
            intro y7 R7 N7
            refine ⟨?_, fun a ha => ?_, N7⟩
            · rw [R7]; simp [run, RI.sem, v36, y610]
            · rw [R7]; simp [run, RI.sem, Function.update_of_ne ha]
          refine (H.seq (r2 := 0) t7 (fun y7 ⟨e51, F7, N7⟩ => H_op (Nat.zero_le _) ?_)).mono
            (fun _ h => h) le_rfl
          refine newk _ ?_ ?_ ?_ (fun a ha a1 a2 => ?_) (fun z hz => ?_)
            (fun j jV jh jlt => hlt.trans_le (q6 j jV jh jlt))
          · simp only [Op.eff]; rw [F7 50 (by decide), y650]; exact p
          · exact e51
          · simp only [Op.eff, Function.update_self]
            rw [N7 52 (by decide), N7 0 (by decide), N60 52 (by decide), N60 0 (by decide), hc, g0,
              Nat.add_zero]
          · simp only [Op.eff]; rw [F7 a a2, G6 a ha]
          · simp only [Op.eff]; rw [Function.update_of_ne (by omega), N7 z (by omega), N60 z (by omega)]
        · have hge : rat st h j0 ≤ rat st h kk := by
            refine not_lt.1 (fun c => hc4 ?_)
            show y6.R 36 < y6.R 51
            rwa [v36, y651, q5]
          refine ⟨⟨⟨fun hn => absurd q3 (hn j0 q1 q2 |> fun x => by omega), fun _ => ?_⟩,
            fun a ha => ?_⟩, fun z hz => N60 z (by omega)⟩
          · refine ⟨by rw [y650]; exact p, j0, q1, q2, by omega,
              by rw [N60 53 (by decide)]; exact q4, by rw [y651]; exact q5,
              fun j jV jh jlt => ?_, q7⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 jlt with c | c
            · exact q6 j jV jh c
            · have e : j = kk := Fin.ext c
              rw [e]; exact hge
          · rw [G6 a (fun c => ha (by unfold Reg; omega))]; exact J2 a ha
      · have hnone : ∀ j ∈ st.V, h j ≠ 0 → ¬ j.val < k := by
          intro j jV jh c
          have := (J1.some ⟨j, jV, jh, c⟩).1
          apply hc3
          show y6.R 10 < y6.R 50
          rw [y610, y650, this]; exact one_pos
        have t7 : H (code [.add 51 36 10, .add 50 11 10]) y6 (fun y7 => y7.R 51 = rat st h kk ∧
            y7.R 50 = 1 ∧ (∀ a, a ≠ 50 → a ≠ 51 → y7.R a = y6.R a) ∧
            ∀ z < 100, y7.N z = y6.N z) 2 := by
          have a11 : y6.R 11 = 1 := by rw [G6 11 (by omega), c11]
          refine H_codeK (c := 50) (by simp [RI.ok]) (by rw [N60 0 (by decide), g0])
            (by rw [N60 1 (by decide), g1]) (by simp [cost, RI.cost]) (by decide)
            (fun y7 R7 N7 => ⟨?_, ?_, fun a a1 a2 => ?_, N7⟩)
          · rw [R7]; simp [run, RI.sem, v36, y610]
          · rw [R7]; simp [run, RI.sem, y610, a11]
          · rw [R7]; simp [run, RI.sem, Function.update_of_ne a1, Function.update_of_ne a2]
        refine (H.seq (r2 := 0) t7 (fun y7 ⟨e51, e50, F7, N7⟩ => H_op (Nat.zero_le _) ?_)).mono
          (fun _ h => h) le_rfl
        have jmp : ∀ y8 : Mem, (∀ z ≤ 52, y8.N z = y.N z) → y8.N 0 < y8.N 1 := fun y8 h => by
          rw [h 0 (by decide), h 1 (by decide), g0, g1]; exact Nat.one_pos
        have res : (MinSt st h (k + 1) (Op.eff (.nadd 53 52 0) y7) ∧
            (∀ a, ¬ Reg a → (Op.eff (.nadd 53 52 0) y7).R a = s.R a)) ∧
            ∀ z ≤ 52, (Op.eff (.nadd 53 52 0) y7).N z = y.N z := by
          refine newk _ ?_ ?_ ?_ (fun a ha a1 a2 => ?_) (fun z hz => ?_)
            (fun j jV jh jlt => absurd jlt (hnone j jV jh))
          · exact e50
          · exact e51
          · simp only [Op.eff, Function.update_self]
            rw [N7 52 (by decide), N7 0 (by decide), N60 52 (by decide), N60 0 (by decide), hc, g0,
              Nat.add_zero]
          · simp only [Op.eff]; rw [F7 a a1 a2, G6 a ha]
          · simp only [Op.eff]; rw [Function.update_of_ne (by omega), N7 z (by omega), N60 z (by omega)]
        exact ⟨res, jmp _ res.2⟩)
  refine main.mono (fun y ⟨⟨a, b⟩, N'⟩ => ⟨a, b, fun z hz => by
    rw [N' z (by omega), N0 z (by omega)]⟩) le_rfl

/-! ### The step -/

def tauS : Stmt :=
  code [.const 37 (1/4294967296), .div 37 37 101, .div 37 37 101, .div 37 37 101,
    .add 38 37 10, .add 39 11 10]

def pickS : Stmt :=
  .ite (.rlt 10 50)
    (.ite (.rlt 51 37)
      (.seq (code [.add 38 51 10, .load 31 ⟨11, 0, 0, 53⟩, .load 32 ⟨16, 0, 0, 53⟩, .mul 34 31 32])
        (.ite (.rlt 34 10) (code [.add 39 12 10]) .skip))
      .skip)
    .skip

def updBody : Stmt :=
  code [.load 31 ⟨12, 0, 0, 52⟩, .load 32 ⟨16, 0, 0, 52⟩, .load 33 ⟨11, 0, 0, 52⟩,
    .mul 32 40 32, .mul 32 32 31, .add 33 33 32, .store ⟨11, 0, 0, 52⟩ 33]

def stepS : Stmt :=
  .seq minS (.seq tauS (.seq pickS (.seq (code [.mul 40 39 38]) (forN 52 3 updBody))))

lemma tau_eq (n : ℕ) : tau n = 1 / 4294967296 / (n : ℝ) / n / n := by
  unfold tau eta K Hc
  rw [div_div, div_div, div_div, div_div]
  congr 1
  ring

lemma pick_none (st : St m n) (h : Fin n → ℝ) (hn : ∀ j ∈ st.V, h j ≠ 0 → False) :
    tstep st h = tau n ∧ xi st h = 1 := by
  have e : ¬ (st.V.filter (fun j => h j ≠ 0)).Nonempty := by
    rintro ⟨j, hj⟩
    rw [mem_filter] at hj
    exact hn j hj.1 hj.2
  have a : tstep st h = tau n := by
    unfold tstep tstar
    rw [dif_neg e, min_self]
  exact ⟨a, by unfold xi; rw [if_pos a]⟩

lemma pick_some (st : St m n) (h : Fin n → ℝ) (j0 : Fin n) (q1 : j0 ∈ st.V) (q2 : h j0 ≠ 0)
    (q6 : ∀ j ∈ st.V, h j ≠ 0 → rat st h j0 ≤ rat st h j)
    (q7 : ∀ j ∈ st.V, h j ≠ 0 → j.val < j0.val → rat st h j0 < rat st h j) :
    (rat st h j0 < tau n → tstep st h = rat st h j0 ∧
      xi st h = if 0 ≤ st.x j0 * h j0 then 1 else -1) ∧
    (¬ rat st h j0 < tau n → tstep st h = tau n ∧ xi st h = 1) := by
  have hne : (st.V.filter (fun j => h j ≠ 0)).Nonempty := ⟨j0, mem_filter.2 ⟨q1, q2⟩⟩
  have ts : tstar st h = rat st h j0 := by
    unfold tstar
    rw [dif_pos hne]
    refine le_antisymm (inf'_le _ (mem_filter.2 ⟨q1, q2⟩)) (le_inf' _ _ (fun j hj => ?_))
    rw [mem_filter] at hj
    exact q6 j hj.1 hj.2
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have a : tstep st h = rat st h j0 := by
      unfold tstep; rw [ts, min_eq_right hlt.le]
    refine ⟨a, ?_⟩
    have mem : j0 ∈ st.V.filter (fun j => h j ≠ 0 ∧ (1 - |st.x j|) / |h j| = tstar st h) :=
      mem_filter.2 ⟨q1, q2, ts.symm⟩
    have hne2 : (st.V.filter (fun j => h j ≠ 0 ∧ (1 - |st.x j|) / |h j| = tstar st h)).Nonempty :=
      ⟨j0, mem⟩
    have mn : (st.V.filter (fun j => h j ≠ 0 ∧ (1 - |st.x j|) / |h j| = tstar st h)).min' hne2
        = j0 := by
      refine le_antisymm (min'_le _ _ mem) (le_min' _ _ _ (fun j hj => ?_))
      rw [mem_filter] at hj
      refine not_lt.1 (fun c => ?_)
      have := q7 j hj.1 hj.2.1 c
      rw [← ts] at this
      have e2 : rat st h j = tstar st h := hj.2.2
      exact lt_irrefl _ (e2 ▸ this)
    unfold xi
    rw [if_neg (by rw [a]; exact hlt.ne), dif_pos hne2]
    simp only [mn]
  · have a : tstep st h = tau n := by
      unfold tstep; rw [ts, min_eq_left (not_lt.1 hge)]
    exact ⟨a, by unfold xi; rw [if_pos a]⟩

lemma tauS_spec (n : ℕ) (s : Mem) (h101 : s.R 101 = n) (c10 : s.R 10 = 0) (c11 : s.R 11 = 1)
    (g0 : s.N 0 = 0) (g1 : s.N 1 = 1) :
    H tauS s (fun s' => s'.R 37 = tau n ∧ s'.R 38 = tau n ∧ s'.R 39 = 1 ∧
      (∀ a, a ≠ 37 → a ≠ 38 → a ≠ 39 → s'.R a = s.R a) ∧ ∀ y < 100, s'.N y = s.N y) 5 := by
  refine H_codeK (c := 52) (by simp [RI.ok]) g0 g1 (by simp [cost, RI.cost]) (by decide)
    (fun s' R' N' => ?_)
  have c : ((1/4294967296 : ℚ) : ℝ) = 1 / 4294967296 := by push_cast; ring
  refine ⟨?_, ?_, ?_, fun a a1 a2 a3 => ?_, N'⟩
  · rw [R', tau_eq]
    simp (disch := omega) only [run, List.foldl, RI.sem, Function.update_self,
      Function.update_of_ne, h101, c10, c11, c]
  · rw [R', tau_eq]
    simp (disch := omega) only [run, List.foldl, RI.sem, Function.update_self,
      Function.update_of_ne, h101, c10, c11, c, add_zero]
  · rw [R']
    simp (disch := omega) only [run, List.foldl, RI.sem, Function.update_self,
      Function.update_of_ne, c10, c11, add_zero]
  · rw [R']
    simp only [run, List.foldl, RI.sem]
    rw [Function.update_of_ne a3, Function.update_of_ne a2, Function.update_of_ne a1,
      Function.update_of_ne a1, Function.update_of_ne a1, Function.update_of_ne a1]

lemma pickS_spec (st : St m n) (h : Fin n → ℝ) (s : Mem) (hB : Base2 m n s)
    (M : MinSt st h n s) (e37 : s.R 37 = tau n) (e38 : s.R 38 = tau n) (e39 : s.R 39 = 1)
    (hx : ∀ j : Fin n, s.R (bx m n + j) = st.x j) (hh : ∀ j : Fin n, s.R (bg m n + j) = h j) :
    H pickS s (fun s' => s'.R 38 = tstep st h ∧ s'.R 39 = xi st h ∧
      (∀ a, ¬ Reg a → s'.R a = s.R a) ∧ ∀ y < 30, s'.N y = s.N y) 6 := by
  have lb : 102 ≤ bx m n ∧ bx m n + n ≤ bV m n ∧ bV m n + n ≤ bg m n ∧ bx m n + n ≤ bg m n := by
    have l := lay m n
    omega
  obtain ⟨l1, l2, l3, l4⟩ := lb
  have g0 := hB.idx.i0
  have g1 := hB.idx.i1
  have j01 : s.N 0 < s.N 1 := by rw [g0, g1]; exact Nat.one_pos
  unfold pickS
  refine (H_when (c := .rlt 10 50) (r := 5) j01 (fun h1 => ?_) (fun h1 => ?_)).mono
    (fun _ h => h) (by simp [Cond.cost])
  swap
  · have hn : ∀ j ∈ st.V, h j ≠ 0 → False := by
      intro j jV jh
      have := (M.some ⟨j, jV, jh, j.isLt⟩).1
      apply h1
      show s.R 10 < s.R 50
      rw [hB.cst.c0, this]; exact one_pos
    obtain ⟨a, b⟩ := pick_none st h hn
    exact ⟨by rw [e38, a], by rw [e39, b], fun _ _ => rfl, fun _ _ => rfl⟩
  have hex : ∃ j ∈ st.V, h j ≠ 0 ∧ j.val < n := by
    by_contra c
    push Not at c
    have := M.none (fun j jV jh => not_lt.2 (c j jV jh))
    have x : s.R 10 < s.R 50 := h1
    rw [hB.cst.c0, this] at x
    exact lt_irrefl _ x
  obtain ⟨_, j0, q1, q2, _, q4, q5, q6, q7⟩ := M.some hex
  obtain ⟨P1, P2⟩ := pick_some st h j0 q1 q2 (fun j a b => q6 j a b j.isLt) q7
  refine (H_when (c := .rlt 51 37) (r := 4) j01 (fun h2 => ?_) (fun h2 => ?_)).mono
    (fun _ h => h) (by simp [Cond.cost])
  swap
  · have : ¬ rat st h j0 < tau n := by
      intro c; apply h2
      show s.R 51 < s.R 37
      rw [q5, e37]; exact c
    obtain ⟨a, b⟩ := P2 this
    exact ⟨by rw [e38, a], by rw [e39, b], fun _ _ => rfl, fun _ _ => rfl⟩
  have hlt : rat st h j0 < tau n := by
    have : s.R 51 < s.R 37 := h2
    rwa [q5, e37] at this
  obtain ⟨P3, P4⟩ := P1 hlt
  have j53 : s.N 53 = j0.val := q4
  have t1 : H (code [.add 38 51 10, .load 31 ⟨11, 0, 0, 53⟩, .load 32 ⟨16, 0, 0, 53⟩,
      .mul 34 31 32]) s (fun s' => s'.R 38 = rat st h j0 ∧ s'.R 34 = st.x j0 * h j0 ∧
        (∀ a, a ≠ 38 → a ≠ 31 → a ≠ 32 → a ≠ 34 → s'.R a = s.R a) ∧
        ∀ y < 100, s'.N y = s.N y) 2 := by
    have eX : Ad.val ⟨11, 0, 0, 53⟩ s.N = bx m n + j0 :=
      ad_vec _ _ _ _ _ g0 hB.idx.i11 j53
    have eH : Ad.val ⟨16, 0, 0, 53⟩ s.N = bg m n + j0 :=
      ad_vec _ _ _ _ _ g0 hB.idx.i16 j53
    have := j0.isLt
    refine H_codeK (c := 54) (by simp [RI.ok, Ad.ok]) g0 g1 (by simp [cost, RI.cost]) (by decide)
      (fun s' R' N' => ?_)
    have v1 : s'.R = Function.update (Function.update (Function.update
        (Function.update s.R 38 (rat st h j0)) 31 (st.x j0)) 32 (h j0)) 34 (st.x j0 * h j0) := by
      rw [R']
      simp (disch := omega) only [run, List.foldl, RI.sem, Function.update_self,
        Function.update_of_ne, eX, eH, hx, hh, q5, hB.cst.c0, add_zero]
    refine ⟨?_, ?_, fun a a1 a2 a3 a4 => ?_, N'⟩
    · rw [v1]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · rw [v1]; simp only [Function.update_self]
    · rw [v1]
      rw [Function.update_of_ne a4, Function.update_of_ne a3, Function.update_of_ne a2,
        Function.update_of_ne a1]
  refine (H.seq (r2 := 2) t1 (fun y ⟨v38, v34, F, N⟩ => ?_)).mono (fun _ h => h) le_rfl
  have jy : y.N 0 < y.N 1 := by rw [N 0 (by decide), N 1 (by decide)]; exact j01
  have y10 : y.R 10 = 0 := by
    rw [F 10 (by decide) (by decide) (by decide) (by decide), hB.cst.c0]
  have keep : ∀ a, ¬ Reg a → y.R a = s.R a := fun a ha =>
    F a (fun c => ha (by unfold Reg; omega)) (fun c => ha (by unfold Reg; omega))
      (fun c => ha (by unfold Reg; omega)) (fun c => ha (by unfold Reg; omega))
  refine (H_when (c := .rlt 34 10) (r := 1) jy (fun h3 => ?_) (fun h3 => ?_)).mono
    (fun _ h => h) (by simp [Cond.cost])
  · have hneg : ¬ 0 ≤ st.x j0 * h j0 := by
      have : y.R 34 < y.R 10 := h3
      rw [v34, y10] at this
      exact not_le.2 this
    have ym : y.R 12 = -1 := by
      rw [F 12 (by decide) (by decide) (by decide) (by decide), hB.cst.cm]
    refine H_codeK (c := 52) (by simp [RI.ok]) (by rw [N 0 (by decide), g0])
      (by rw [N 1 (by decide), g1]) (by simp [cost, RI.cost]) (by decide)
      (fun s' R' N' => ?_)
    have v1 : s'.R = Function.update y.R 39 (-1) := by
      rw [R']; simp only [run, List.foldl, RI.sem, ym, y10, add_zero]
    refine ⟨?_, ?_, fun a ha => ?_, fun z hz => by rw [N' z (by omega), N z (by omega)]⟩
    · rw [v1, Function.update_of_ne (by decide), v38, P3]
    · rw [v1, Function.update_self, P4, if_neg hneg]
    · rw [v1, Function.update_of_ne (fun c => ha (by unfold Reg; omega))]; exact keep a ha
  · have hpos : 0 ≤ st.x j0 * h j0 := by
      refine not_lt.1 (fun c => h3 ?_)
      show y.R 34 < y.R 10
      rwa [v34, y10]
    refine ⟨by rw [v38, P3], ?_, keep, fun z hz => N z (by omega)⟩
    rw [F 39 (by decide) (by decide) (by decide) (by decide), e39, P4, if_pos hpos]

lemma updS_spec (V : Finset (Fin n)) (x h : Fin n → ℝ) (c : ℝ) (s : Mem) (hB : Base2 m n s)
    (hx : ∀ j : Fin n, s.R (bx m n + j) = x j) (hV : ∀ j : Fin n, s.R (bV m n + j) = ind V j)
    (hh : ∀ j : Fin n, s.R (bg m n + j) = h j) (h40 : s.R 40 = c) :
    H (forN 52 3 updBody) s (fun s' =>
      (∀ j : Fin n, s'.R (bx m n + j) = x j + c * h j * ind V j) ∧
      (∀ a, ¬ Reg a → (∀ j < n, a ≠ bx m n + j) → s'.R a = s.R a) ∧
      ∀ y < 30, s'.N y = s.N y) (n * 3) := by
  have lb : bV m n = bx m n + n ∧ bx m n + n + n ≤ bg m n ∧ 102 ≤ bx m n := by
    have l := lay m n
    omega
  obtain ⟨l1, l2, l3⟩ := lb
  set val : ℕ → ℝ := fun j => if hj : j < n then x ⟨j, hj⟩ + c * h ⟨j, hj⟩ * ind V ⟨j, hj⟩ else 0
    with hval
  have g0 := hB.idx.i0
  have g1 := hB.idx.i1
  have main := H_map1 (c := 52) (bnd := 3) (K := n) (r := 3) (body := updBody)
    (fun j => bx m n + j) val (fun a => 31 ≤ a ∧ a < 34) (by decide) (by decide) s g0 g1 hB.idx.i3
    (fun i _ j _ e => by omega) (fun i hi => by omega)
    (fun k hk y hc hN hf => by
      have y0 : y.N 0 = 0 := by rw [hN 0 (by decide), g0]
      have y1 : y.N 1 = 1 := by rw [hN 1 (by decide), g1]
      have eV : Ad.val ⟨12, 0, 0, 52⟩ y.N = bV m n + k :=
        ad_vec _ _ _ _ _ y0 (by rw [hN 12 (by decide), hB.idx.i12]) hc
      have eH : Ad.val ⟨16, 0, 0, 52⟩ y.N = bg m n + k :=
        ad_vec _ _ _ _ _ y0 (by rw [hN 16 (by decide), hB.idx.i16]) hc
      have eX : Ad.val ⟨11, 0, 0, 52⟩ y.N = bx m n + k :=
        ad_vec _ _ _ _ _ y0 (by rw [hN 11 (by decide), hB.idx.i11]) hc
      set kk : Fin n := ⟨k, hk⟩ with hkk
      have vV : y.R (bV m n + k) = ind V kk := by
        rw [hf _ (by omega) (fun i hi => by omega)]; exact hV kk
      have vH : y.R (bg m n + k) = h kk := by
        rw [hf _ (by omega) (fun i hi => by omega)]; exact hh kk
      have vX : y.R (bx m n + k) = x kk := by
        rw [hf _ (by omega) (fun i hi => by omega)]; exact hx kk
      have v40 : y.R 40 = c := by
        rw [hf 40 (by omega) (fun i hi => by omega)]; exact h40
      unfold updBody
      refine H_codeK (c := 53) (by simp [RI.ok, Ad.ok]) y0 y1 (by simp [cost, RI.cost])
        (by decide) (fun y' R' N' => ?_)
      have e : y'.R = Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update y.R 31 (ind V kk)) 32 (h kk))
          33 (x kk)) 32 (c * h kk)) 32 (c * h kk * ind V kk))
          33 (x kk + c * h kk * ind V kk)) (bx m n + k) (x kk + c * h kk * ind V kk) := by
        rw [R']
        simp (disch := omega) only [run, List.foldl, RI.sem, Function.update_self,
          Function.update_of_ne, eV, eH, eX, vV, vH, vX, v40]
      refine ⟨?_, fun a ha hne => ?_, fun z hz => N' z (by omega)⟩
      · rw [e, Function.update_self]
        simp only [hval, dif_pos hk, ← hkk]
      · rw [e, Function.update_of_ne hne,
          Function.update_of_ne (fun q => ha (by omega)),
          Function.update_of_ne (fun q => ha (by omega)),
          Function.update_of_ne (fun q => ha (by omega)),
          Function.update_of_ne (fun q => ha (by omega)),
          Function.update_of_ne (fun q => ha (by omega)),
          Function.update_of_ne (fun q => ha (by omega))])
  refine main.mono (fun y ⟨a, b, N'⟩ => ⟨fun j => ?_, fun a ha hne => b a (fun q => ha (by unfold Reg; omega)) hne,
    fun z hz => N' z (by omega)⟩) le_rfl
  rw [a j.val j.isLt]
  simp only [hval, dif_pos j.isLt, Fin.eta]

lemma stepS_spec (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Fin n → ℝ) (s : Mem)
    (hB : Base2 m n s) (hin : Inp3 A st s.R) (h101 : s.R 101 = n)
    (hh : ∀ j : Fin n, s.R (bg m n + j) = h j) :
    H stepS s (fun s' => Inp3 A (preState st h) s'.R ∧ Base2 m n s' ∧
      s'.R 100 = s.R 100 ∧ s'.R 101 = s.R 101 ∧ ∀ y < 30, s'.N y = s.N y)
      (n * 12 + (5 + (6 + (1 + n * 3)))) := by
  have l := lay m n
  unfold stepS
  refine H.seq (minS_spec st h s hB hin.x hin.V hh) (fun y ⟨M, F1, N1⟩ => ?_)
  have B1 : Base2 m n y := hB.congr N1 (fun a a1 a2 => F1 a (by unfold Reg; omega))
  have y101 : y.R 101 = n := by rw [F1 101 (by unfold Reg; omega), h101]
  refine H.seq (tauS_spec n y y101 B1.cst.c0 B1.cst.c1 B1.idx.i0 B1.idx.i1)
    (fun z ⟨e37, e38, e39, F2, N2⟩ => ?_)
  have F2' : ∀ a, ¬ (37 ≤ a ∧ a < 40) → z.R a = y.R a := fun a ha =>
    F2 a (by omega) (by omega) (by omega)
  have B2 : Base2 m n z := B1.congr (fun x hx => N2 x (by omega))
    (fun a a1 a2 => F2' a (by omega))
  have M2 : MinSt st h n z := by
    refine ⟨fun q => by rw [F2' 50 (by omega)]; exact M.none q, fun q => ?_⟩
    obtain ⟨p, j0, q1, q2, q3, q4, q5, q6, q7⟩ := M.some q
    exact ⟨by rw [F2' 50 (by omega)]; exact p, j0, q1, q2, q3,
      by rw [N2 53 (by decide)]; exact q4, by rw [F2' 51 (by omega)]; exact q5, q6, q7⟩
  have G2 : ∀ a, ¬ Reg a → z.R a = s.R a := fun a ha => by
    rw [F2' a (fun c => ha (by unfold Reg; omega)), F1 a ha]
  refine H.seq (pickS_spec st h z B2 M2 e37 e38 e39
    (fun j => by rw [G2 _ (by unfold Reg; omega)]; exact hin.x j)
    (fun j => by rw [G2 _ (by unfold Reg; omega)]; exact hh j))
    (fun w ⟨w38, w39, F3, N3⟩ => ?_)
  have G3 : ∀ a, ¬ Reg a → w.R a = s.R a := fun a ha => by rw [F3 a ha, G2 a ha]
  have c1 : H (code [.mul 40 39 38]) w (fun s' => s'.R 40 = xi st h * tstep st h ∧
      (∀ a, a ≠ 40 → s'.R a = w.R a) ∧ ∀ y < 100, s'.N y = w.N y) 1 := by
    refine H_codeK (c := 52) (by simp [RI.ok]) (by rw [N3 0 (by decide), B2.idx.i0])
      (by rw [N3 1 (by decide), B2.idx.i1]) (by simp [cost, RI.cost]) (by decide)
      (fun s' R' N' => ⟨?_, fun a ha => ?_, N'⟩)
    · rw [R']; simp [run, RI.sem, w38, w39]
    · rw [R']; simp [run, RI.sem, Function.update_of_ne ha]
  refine H.seq c1 (fun v ⟨v40, F4, N4⟩ => ?_)
  have G4 : ∀ a, ¬ Reg a → v.R a = s.R a := fun a ha => by
    rw [F4 a (fun c => ha (by unfold Reg; omega)), G3 a ha]
  have N4' : ∀ x < 30, v.N x = s.N x := fun x hx => by
    rw [N4 x (by omega), N3 x hx, N2 x (by omega), N1 x hx]
  -- constants survive
  have cst : ∀ a, 10 ≤ a → a < 15 → v.R a = s.R a := by
    intro a a1 a2
    rw [F4 a (by omega), G3 a (by unfold Reg; omega)]
  have B4 : Base2 m n v := hB.congr N4' cst
  refine (updS_spec st.V st.x h (xi st h * tstep st h) v B4
    (fun j => by rw [G4 _ (by unfold Reg; omega)]; exact hin.x j)
    (fun j => by rw [G4 _ (by unfold Reg; omega)]; exact hin.V j)
    (fun j => by rw [G4 _ (by unfold Reg; omega)]; exact hh j) v40).mono
    (fun u ⟨ux, F5, N5⟩ => ?_) le_rfl
  have G5 : ∀ a, ¬ Reg a → (∀ j < n, a ≠ bx m n + j) → u.R a = s.R a := fun a ha hne => by
    rw [F5 a ha hne, G4 a ha]
  refine ⟨⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩,
    ?_, ?_, ?_, fun x hx => by rw [N5 x hx, N4' x hx]⟩
  · have : i.val * n + j.val < m * n := by
      calc i.val * n + j.val < i.val * n + n := by have := j.isLt; omega
        _ = (i.val + 1) * n := by ring
        _ ≤ m * n := Nat.mul_le_mul_right _ i.isLt
    rw [G5 _ (by unfold Reg; omega) (fun k hk => by unfold bx; omega)]; exact hin.a i j
  · rw [ux j]
    show _ = if j ∈ st.V then st.x j + xi st h * tstep st h * h j else st.x j
    unfold ind
    split_ifs <;> ring
  · rw [G5 _ (by unfold Reg; omega) (fun k hk => by omega)]; exact hin.V j
  · have : i.val * n + j.val < m * n := by
      calc i.val * n + j.val < i.val * n + n := by have := j.isLt; omega
        _ = (i.val + 1) * n := by ring
        _ ≤ m * n := Nat.mul_le_mul_right _ i.isLt
    rw [G5 _ (by unfold Reg; omega) (fun k hk => by omega)]; exact hin.T i j
  · rw [G5 _ (by unfold Reg; omega) (fun k hk => by omega)]; exact hin.c i
  · rw [G5 _ (by unfold Reg; omega) (fun k hk => by omega)]; exact hin.r i
  · exact B4.congr N5 (fun a a1 a2 => F5 a (by unfold Reg; omega) (fun j _ => by omega))
  · exact G5 100 (by unfold Reg; omega) (fun k _ => by omega)
  · exact G5 101 (by unfold Reg; omega) (fun k _ => by omega)

end VecBalPoly.Dev.P23
end

section
set_option autoImplicit false

namespace VecBalPoly.Dev.P23

open Finset VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P VecBalPoly.Dev.L21 Matrix

variable {m n : ℕ}

lemma cellLt {i j m n : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  calc i * n + j < i * n + n := by omega
    _ = (i + 1) * n := by ring
    _ ≤ m * n := Nat.mul_le_mul_right _ hi

/-! ### The initial state -/

def tBody : Stmt :=
  .seq (code [.load 31 ⟨10, 50, 3, 52⟩])
    (.ite (.rlt 31 10) (code [.store ⟨13, 50, 3, 52⟩ 11])
      (.ite (.rlt 10 31) (code [.store ⟨13, 50, 3, 52⟩ 11]) (code [.store ⟨13, 50, 3, 52⟩ 10])))

def initS : Stmt :=
  .seq (code [.const 10 0, .const 11 1, .const 12 (-1), .const 13 256, .const 14 16])
    (.seq (forN 52 3 (code [.store ⟨11, 0, 0, 52⟩ 10]))
      (.seq (forN 52 3 (code [.store ⟨12, 0, 0, 52⟩ 11]))
        (.seq (forN 50 2 (forN 52 3 tBody))
          (.seq (forN 52 2 (code [.store ⟨14, 0, 0, 52⟩ 10]))
            (forN 52 2 (code [.store ⟨15, 0, 0, 52⟩ 10]))))))

/-- Fill the vector at base `N[b]` of length `N[bnd]` with `R[src]`. -/
lemma fill_spec (b bnd src K B : ℕ) (v : ℝ) (hbnd : bnd < 52) (hb : b < 52) (hsrc : ¬ 100 ≤ src)
    (hsrc' : src < 20) (hB : 102 ≤ B) (s : Mem) (g0 : s.N 0 = 0) (g1 : s.N 1 = 1)
    (hK : s.N bnd = K) (hN : s.N b = B) (hv : s.R src = v) :
    H (forN 52 bnd (code [.store ⟨b, 0, 0, 52⟩ src])) s (fun s' => (∀ j < K, s'.R (B + j) = v) ∧
      (∀ a, (∀ j < K, a ≠ B + j) → s'.R a = s.R a) ∧ ∀ y < 52, s'.N y = s.N y) 0 := by
  have main := H_map1 (c := 52) (bnd := bnd) (K := K) (r := 0)
    (body := code [.store ⟨b, 0, 0, 52⟩ src]) (fun j => B + j) (fun _ => v) (fun _ => False)
    (by decide) hbnd s g0 g1 hK (fun i _ j _ e => by omega) (fun i _ h => h)
    (fun k hk y hc hNy hf => by
      have y0 : y.N 0 = 0 := by rw [hNy 0 (by decide), g0]
      have y1 : y.N 1 = 1 := by rw [hNy 1 (by decide), g1]
      have e : Ad.val ⟨b, 0, 0, 52⟩ y.N = B + k :=
        ad_vec _ _ _ _ _ y0 (by rw [hNy b hb, hN]) hc
      have vy : y.R src = v := by
        rw [hf src (fun h => h) (fun i _ => by omega)]; exact hv
      refine H_codeK (c := 53) (by simp [RI.ok, Ad.ok]; omega) y0 y1 (by simp [cost, RI.cost])
        (by decide) (fun y' R' N' => ?_)
      have er : y'.R = Function.update y.R (B + k) v := by
        rw [R']; simp only [run, List.foldl, RI.sem, e, vy]
      refine ⟨by rw [er, Function.update_self], fun a _ ha => by rw [er, Function.update_of_ne ha],
        fun x hx => N' x (by omega)⟩)
  exact main.mono (fun y ⟨p, q, r⟩ => ⟨p, fun a ha => q a (fun h => h) ha, r⟩) (by simp)

lemma initS_spec (A : Matrix (Fin m) (Fin n) ℝ) (s : Mem) (hI : Idx m n s.N)
    (hA : ∀ (i : Fin m) (j : Fin n), s.R (102 + i * n + j) = A i j) :
    H initS s (fun s' => Inp3 A (initState A) s'.R ∧ Base2 m n s' ∧
      s'.R 100 = s.R 100 ∧ s'.R 101 = s.R 101) (m * (n * 2)) := by
  have l := lay m n
  have ex : bx m n = 102 + m * n := rfl
  have eV : bV m n = bx m n + n := rfl
  have eT : bT m n = bV m n + n := rfl
  have ec : bc m n = bT m n + m * n := rfl
  have er : br m n = bc m n + m := rfl
  have t0 : H (code [.const 10 0, .const 11 1, .const 12 (-1), .const 13 256, .const 14 16]) s
      (fun y => Cst y.R ∧ (∀ a, 20 ≤ a → y.R a = s.R a) ∧ ∀ x < 100, y.N x = s.N x) 0 := by
    refine H_codeK (c := 52) (by simp [RI.ok]) hI.i0 hI.i1 (by simp [cost, RI.cost]) (by decide)
      (fun y R' N' => ⟨?_, fun a ha => ?_, N'⟩)
    · constructor <;> rw [R'] <;> simp [run, RI.sem, Function.update_apply]
    · rw [R']
      simp only [run, List.foldl, RI.sem]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
  unfold initS
  refine (H.seq (r2 := m * (n * 2)) t0 (fun s1 ⟨c1, F1, N1⟩ => ?_)).mono (fun _ h => h) (by omega)
  have I1 : Idx m n s1.N := hI.congr (fun x hx => N1 x (by omega))
  have t2 := fill_spec 11 3 10 n (bx m n) 0 (by decide) (by decide) (by decide) (by decide)
    (by omega) s1 I1.i0 I1.i1 I1.i3 I1.i11 c1.c0
  refine (H.seq (r2 := m * (n * 2)) t2 (fun s2 ⟨x2, F2, N2⟩ => ?_)).mono (fun _ h => h) (by omega)
  have I2 : Idx m n s2.N := I1.congr (fun x hx => N2 x (by omega))
  have c2 : Cst s2.R := c1.congr (fun a a1 a2 => F2 a (fun j _ => by omega))
  have t3 := fill_spec 12 3 11 n (bV m n) 1 (by decide) (by decide) (by decide) (by decide)
    (by omega) s2 I2.i0 I2.i1 I2.i3 I2.i12 c2.c1
  refine (H.seq (r2 := m * (n * 2)) t3 (fun s3 ⟨x3, F3, N3⟩ => ?_)).mono (fun _ h => h) (by omega)
  have I3 : Idx m n s3.N := I2.congr (fun x hx => N3 x (by omega))
  have c3 : Cst s3.R := c2.congr (fun a a1 a2 => F3 a (fun j _ => by omega))
  have A3 : ∀ (i : Fin m) (j : Fin n), s3.R (102 + i * n + j) = A i j := by
    intro i j
    have : i.val * n + j.val < m * n := cellLt i.isLt j.isLt
    rw [F3 _ (fun k _ => by omega), F2 _ (fun k _ => by omega), F1 _ (by omega)]
    exact hA i j
  set val : ℕ → ℕ → ℝ := fun i j =>
    if h : i < m ∧ j < n then (if A ⟨i, h.1⟩ ⟨j, h.2⟩ ≠ 0 then 1 else 0) else 0 with hval
  have t4 : H (forN 50 2 (forN 52 3 tBody)) s3 (fun y =>
      (∀ i < m, ∀ j < n, y.R (bT m n + i * n + j) = val i j) ∧
      (∀ a, ¬ Reg a → (∀ i < m, ∀ j < n, a ≠ bT m n + i * n + j) → y.R a = s3.R a) ∧
      ∀ x < 50, y.N x = s3.N x) (m * (n * 2)) := by
    refine H_mapRow (c := 50) (bnd := 2) (K := m) (L := n) (r := n * 2)
      (fun i j => bT m n + i * n + j) val (by decide) (by decide) s3 I3.i0 I3.i1 I3.i2
      (fun i _ j hj i' _ j' hj' e => ?_) (fun i _ j _ h => by unfold Reg at h; omega)
      (fun i hi y hc hNy hf => ?_)
    · have : i * n + j = i' * n + j' := by omega
      have q := congrArg (· / n) this
      have n0 : 0 < n := by omega
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ n0, Nat.div_eq_of_lt hj,
        Nat.add_comm (i' * n), Nat.add_mul_div_right _ _ n0, Nat.div_eq_of_lt hj'] at q
      omega
    have y0 : y.N 0 = 0 := by rw [hNy 0 (by decide), I3.i0]
    have y1 : y.N 1 = 1 := by rw [hNy 1 (by decide), I3.i1]
    have y3 : y.N 3 = n := by rw [hNy 3 (by decide), I3.i3]
    have main := H_map1 (c := 52) (bnd := 3) (K := n) (r := 2) (body := tBody)
      (fun j => bT m n + i * n + j) (val i) (fun a => a = 31) (by decide) (by decide) y y0 y1 y3
      (fun a _ b _ e => by omega) (fun a _ h => by omega)
      (fun k hk z hz hNz hfz => by
        have z0 : z.N 0 = 0 := by rw [hNz 0 (by decide), y0]
        have z1 : z.N 1 = 1 := by rw [hNz 1 (by decide), y1]
        have z50 : z.N 50 = i := by rw [hNz 50 (by decide), hc]
        have z3 : z.N 3 = n := by rw [hNz 3 (by decide), y3]
        have z10 : z.N 10 = 102 := by rw [hNz 10 (by decide), hNy 10 (by decide), I3.i10]
        have z13 : z.N 13 = bT m n := by rw [hNz 13 (by decide), hNy 13 (by decide), I3.i13]
        have eA : Ad.val ⟨10, 50, 3, 52⟩ z.N = 102 + i * n + k := by
          unfold Ad.val; simp only; rw [z10, z50, z3, hz]
        have eTa : Ad.val ⟨13, 50, 3, 52⟩ z.N = bT m n + i * n + k := by
          unfold Ad.val; simp only; rw [z13, z50, z3, hz]
        have hik : i * n + k < m * n := cellLt hi hk
        have vA : z.R (102 + i * n + k) = A ⟨i, hi⟩ ⟨k, hk⟩ := by
          rw [hfz _ (by omega) (fun a _ => by omega),
            hf _ (by unfold Reg; omega) (fun a ha b hb => ?_)]
          · exact A3 ⟨i, hi⟩ ⟨k, hk⟩
          · omega
        have cz : ∀ a, 10 ≤ a → a < 15 → z.R a = s3.R a := by
          intro a a1 a2
          rw [hfz a (by omega) (fun b _ => by omega),
            hf a (by unfold Reg; omega) (fun b _ d _ => by omega)]
        have t1 : H (code [.load 31 ⟨10, 50, 3, 52⟩]) z (fun w => w.R 31 = A ⟨i, hi⟩ ⟨k, hk⟩ ∧
            (∀ a, a ≠ 31 → w.R a = z.R a) ∧ ∀ x < 100, w.N x = z.N x) 0 := by
          refine H_codeK (c := 53) (by simp [RI.ok, Ad.ok]) z0 z1 (by simp [cost, RI.cost])
            (by decide) (fun w R' N' => ⟨?_, fun a ha => ?_, N'⟩)
          · rw [R']; simp [run, RI.sem, eA, vA]
          · rw [R']; simp [run, RI.sem, Function.update_of_ne ha]
        unfold tBody
        refine (H.seq (r2 := 2) t1 (fun w ⟨w31, F, N'⟩ => ?_)).mono (fun _ h => h) le_rfl
        have w10 : w.R 10 = 0 := by rw [F 10 (by decide), cz 10 (by decide) (by decide), c3.c0]
        have w11 : w.R 11 = 1 := by rw [F 11 (by decide), cz 11 (by decide) (by decide), c3.c1]
        have w0 : w.N 0 = 0 := by rw [N' 0 (by decide), z0]
        have w1 : w.N 1 = 1 := by rw [N' 1 (by decide), z1]
        have eTw : Ad.val ⟨13, 50, 3, 52⟩ w.N = bT m n + i * n + k := by
          rw [Ad_val_congr _ (by simp [Ad.ok]) z.N w.N N', eTa]
        have st : ∀ (src : ℕ) (v : ℝ), w.R src = v → v = val i k →
            H (code [.store ⟨13, 50, 3, 52⟩ src]) w (fun q =>
              q.R (bT m n + i * n + k) = val i k ∧
              (∀ a, ¬ a = 31 → a ≠ bT m n + i * n + k → q.R a = z.R a) ∧
              ∀ x ≤ 52, q.N x = z.N x) 0 := by
          intro src v hv hve
          refine H_codeK (c := 53) (by simp [RI.ok, Ad.ok]) w0 w1 (by simp [cost, RI.cost])
            (by decide) (fun q R' Nq => ?_)
          have eq : q.R = Function.update w.R (bT m n + i * n + k) v := by
            rw [R']; simp only [run, List.foldl, RI.sem, eTw, hv]
          refine ⟨by rw [eq, Function.update_self, hve], fun a a31 ha => ?_,
            fun x hx => by rw [Nq x (by omega), N' x (by omega)]⟩
          rw [eq, Function.update_of_ne ha, F a a31]
        have jmp : ∀ q : Mem, (∀ x ≤ 52, q.N x = z.N x) → q.N 0 < q.N 1 := fun q h => by
          rw [h 0 (by decide), h 1 (by decide), z0, z1]; exact Nat.one_pos
        have val_eq : val i k = if A ⟨i, hi⟩ ⟨k, hk⟩ ≠ 0 then 1 else 0 := by
          simp only [hval, dif_pos (And.intro hi hk)]
        refine (H.ite (c := .rlt 31 10) (r := 1) (fun h => ?_) (fun h => ?_)).mono
          (fun _ h => h) (by simp [Cond.cost])
        · have : w.R 31 < w.R 10 := h
          rw [w31, w10] at this
          exact (st 11 1 w11 (by rw [val_eq, if_pos this.ne])).mono (fun _ h => h) (Nat.zero_le _)
        · have h1 : ¬ A ⟨i, hi⟩ ⟨k, hk⟩ < 0 := by
            intro c; apply h; show w.R 31 < w.R 10; rw [w31, w10]; exact c
          refine (H.ite (c := .rlt 10 31) (r := 0) (fun h2 => ?_) (fun h2 => ?_)).mono
            (fun q hq => ⟨hq, jmp q hq.2.2⟩) (by simp [Cond.cost])
          · have : w.R 10 < w.R 31 := h2
            rw [w31, w10] at this
            exact (st 11 1 w11 (by rw [val_eq, if_pos this.ne'])).mono (fun _ h => h) (Nat.zero_le _)
          · have h3 : ¬ 0 < A ⟨i, hi⟩ ⟨k, hk⟩ := by
              intro c; apply h2; show w.R 10 < w.R 31; rw [w31, w10]; exact c
            have e0 : A ⟨i, hi⟩ ⟨k, hk⟩ = 0 := le_antisymm (not_lt.1 h3) (not_lt.1 h1)
            exact (st 10 0 w10 (by rw [val_eq, if_neg (not_not.2 e0)])).mono
              (fun q hq => ⟨hq, jmp q hq.2.2⟩) le_rfl)
    exact main.mono (fun q ⟨p, fr, nx⟩ => ⟨p, fun a ha hne => fr a
      (fun c => ha (by unfold Reg; omega)) hne, fun x hx => nx x (by omega)⟩) le_rfl
  refine (H.seq (r2 := 0) t4 (fun s4 ⟨x4, F4, N4⟩ => ?_)).mono (fun _ h => h) (by omega)
  have I4 : Idx m n s4.N := I3.congr (fun x hx => N4 x (by omega))
  have c4 : Cst s4.R := c3.congr (fun a a1 a2 =>
    F4 a (by unfold Reg; omega) (fun i _ j _ => by omega))
  have t5 := fill_spec 14 2 10 m (bc m n) 0 (by decide) (by decide) (by decide) (by decide)
    (by omega) s4 I4.i0 I4.i1 I4.i2 I4.i14 c4.c0
  refine (H.seq (r2 := 0) t5 (fun s5 ⟨x5, F5, N5⟩ => ?_)).mono (fun _ h => h) le_rfl
  have I5 : Idx m n s5.N := I4.congr (fun x hx => N5 x (by omega))
  have c5 : Cst s5.R := c4.congr (fun a a1 a2 => F5 a (fun j _ => by omega))
  have t6 := fill_spec 15 2 10 m (br m n) 0 (by decide) (by decide) (by decide) (by decide)
    (by omega) s5 I5.i0 I5.i1 I5.i2 I5.i15 c5.c0
  refine t6.mono (fun s6 ⟨x6, F6, N6⟩ => ?_) le_rfl
  have I6 : Idx m n s6.N := I5.congr (fun x hx => N6 x (by omega))
  have c6 : Cst s6.R := c5.congr (fun a a1 a2 => F6 a (fun j _ => by omega))
  have low : ∀ a, 100 ≤ a → a < 102 → s6.R a = s.R a := by
    intro a a1 a2
    rw [F6 a (fun j _ => by omega), F5 a (fun j _ => by omega),
      F4 a (by unfold Reg; omega) (fun i _ j _ => by omega), F3 a (fun j _ => by omega),
      F2 a (fun j _ => by omega), F1 a (by omega)]
  refine ⟨⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩,
    ⟨I6, c6⟩, low 100 (by decide) (by decide), low 101 (by decide) (by decide)⟩
  · have : i.val * n + j.val < m * n := cellLt i.isLt j.isLt
    rw [F6 _ (fun k _ => by omega), F5 _ (fun k _ => by omega),
      F4 _ (by unfold Reg; omega) (fun a ha b hb => by omega)]
    exact A3 i j
  · have := j.isLt
    rw [F6 _ (fun k _ => by omega), F5 _ (fun k _ => by omega),
      F4 _ (by unfold Reg; omega) (fun a ha b hb => by omega), F3 _ (fun k _ => by omega),
      x2 j j.isLt]
    simp [initState]
  · have := j.isLt
    rw [F6 _ (fun k _ => by omega), F5 _ (fun k _ => by omega),
      F4 _ (by unfold Reg; omega) (fun a ha b hb => by omega), x3 j j.isLt]
    simp [vind, initState]
  · have : i.val * n + j.val < m * n := cellLt i.isLt j.isLt
    rw [F6 _ (fun k _ => by omega), F5 _ (fun k _ => by omega), x4 i i.isLt j j.isLt]
    simp only [hval, dif_pos (And.intro i.isLt j.isLt), Fin.eta, initState, mem_filter, mem_univ,
      true_and]
  · have := i.isLt
    rw [F6 _ (fun k _ => by omega), x5 i i.isLt]
    simp [initState]
  · rw [x6 i i.isLt]
    simp [initState]

end VecBalPoly.Dev.P23
end

section
set_option autoImplicit false
set_option linter.all false

/-! Gram–Schmidt which only projects against the nonzero basis rows: `O(mn²)` operations. -/

namespace VecBalPoly.Dev.P23G

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P VecBalPoly.Dev.L21 MatMulTimeLP Finset Matrix
open Classical

variable {m n : ℕ}
attribute [local irreducible] Ad.val

/-- The indices `< K` of the nonzero basis rows. -/
noncomputable def nz (n : ℕ) (e : ℕ → ℕ → ℝ) (K : ℕ) : List ℕ :=
  (List.range K).filter (fun L => decide (dot n (basis n e L) (basis n e L) ≠ 0))

noncomputable def gsL (n : ℕ) (B : ℕ → ℕ → ℝ) (l : List ℕ) (w : ℕ → ℝ) : ℕ → ℝ :=
  l.foldl (fun w L => gstep n w (B L)) w

lemma nz_succ (e : ℕ → ℕ → ℝ) (K : ℕ) : nz n e (K + 1) =
    nz n e K ++ (if dot n (basis n e K) (basis n e K) ≠ 0 then [K] else []) := by
  unfold nz
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : dot n (basis n e K) (basis n e K) = 0 <;> simp [h]

lemma gsL_nz (e : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (K : ℕ) :
    gsL n (basis n e) (nz n e K) w = gsIn n (basis n e) w K := by
  induction K with
  | zero => rfl
  | succ K ih =>
      rw [nz_succ]
      unfold gsL at ih ⊢
      rw [List.foldl_append, ih]
      simp only [gsIn]
      by_cases h : dot n (basis n e K) (basis n e K) = 0
      · rw [if_neg (not_not.2 h)]
        simp only [List.foldl_nil]
        funext j
        simp [gstep, h]
      · rw [if_pos h]
        rfl

lemma nz_mem (e : ℕ → ℕ → ℝ) (K L : ℕ) (h : L ∈ nz n e K) :
    L < K ∧ dot n (basis n e L) (basis n e L) ≠ 0 := by
  unfold nz at h
  rw [List.mem_filter, List.mem_range] at h
  exact ⟨h.1, by simpa using h.2⟩

lemma nz_length (e : ℕ → ℕ → ℝ) (K : ℕ) : (nz n e K).length ≤ n := by
  have nd : (nz n e K).Nodup := List.nodup_range.filter _
  let v : {L // L ∈ (nz n e K).toFinset} → EuclideanSpace ℝ (Fin n) :=
    fun L => WithLp.toLp 2 (fun j => basis n e L.1 j)
  have inner_eq : ∀ a b, inner ℝ (v a) (v b) = dot n (basis n e a.1) (basis n e b.1) := by
    intro a b
    unfold dot
    rw [← Fin.sum_univ_eq_sum_range (fun j => basis n e a.1 j * basis n e b.1 j)]
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have li : LinearIndependent ℝ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun a h => ?_) (fun a b h => ?_)
    · have := (nz_mem e K a.1 (List.mem_toFinset.1 a.2)).2
      apply this
      rw [← inner_eq, h, inner_zero_left]
    · show inner ℝ (v a) (v b) = 0
      rw [inner_eq]
      exact orth' n e a.1 b.1 (fun c => h (Subtype.ext c))
  have := li.fintype_card_le_finrank
  rw [Fintype.card_coe, List.toFinset_card_of_nodup nd, finrank_euclideanSpace_fin] at this
  exact this

def entS : Stmt := RAM.block [.nconst 55 1000, .nadd 55 55 49, .nload 51 55]

def pushS : Stmt := RAM.block [.nconst 55 1000, .nadd 55 55 960, .nstore 55 50, .nadd 960 960 1]

def gsBody : Stmt :=
  .seq (RAM.block [.nadd 50 45 0, .nadd 48 960 0])
    (.seq (forN 49 48 (.seq entS gsProj))
      (.seq gsNorm (.seq (code [.load 31 ⟨22, 0, 0, 50⟩]) (.ite (.rlt 10 31) pushS .skip))))

def gsS' : Stmt := .seq (.op (.nconst 960 0)) (forN 45 23 gsBody)

def gsCost' (m n : ℕ) : ℕ := rows m n * (n * (n * 2 + (1 + n * 2)) + (n * 2 + 1))

/-- The state of the list of nonzero rows. -/
def ListAt (l : List ℕ) (N : ℕ → ℕ) : Prop :=
  N 960 = l.length ∧ ∀ t (h : t < l.length), N (1000 + t) = l[t]

lemma gsS'_spec (m1 : Mem) (hI : Idx m n m1.N) (h10 : m1.R 10 = 0) (e : ℕ → ℕ → ℝ)
    (he : Emem m n m1.R e) :
    H gsS' m1 (fun m2 => Emem m n m2.R (gsOut n e (rows m n)) ∧
      (∀ k < rows m n, m2.R (bN m n + k) = dot n (basis n e k) (basis n e k)) ∧
      (∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bP m n) → m2.R a = m1.R a) ∧
      ∀ x < 40, m2.N x = m1.N x) (gsCost' m n) := by
  have bs := bases m n
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have bsP : bP m n = bN m n + rows m n := rfl
  have cE : ∀ k < rows m n, ∀ j < n, bE m n + k * n + j < bN m n := fun k hk j hj => by
    have := cell_lt' hk hj; omega
  set m0 := m1.setN 960 0 with hm0
  have s0 : H (.op (.nconst 960 0)) m1 (fun m' => m' = m0) 0 :=
    ⟨_, _, _, Exec.op _ m1, le_rfl, rfl⟩
  have N0 : ∀ x, x ≠ 960 → m0.N x = m1.N x := fun x hx => by
    simp only [hm0, Mem.setN]; exact Function.update_of_ne hx _ _
  unfold gsS' gsCost'
  refine (H.seq (r2 := rows m n * (n * (n * 2 + (1 + n * 2)) + (n * 2 + 1))) s0
    (fun m' hm' => ?_)).mono (fun _ h => h) (by rw [Nat.zero_add])
  subst hm'
  have main := H.for_ (c := 45) (bnd := 23) (K := rows m n)
    (r := n * (n * 2 + (1 + n * 2)) + (n * 2 + 1)) (body := gsBody)
    (J := fun K m' => Emem m n m'.R (gsOut n e K) ∧
      (∀ k < K, m'.R (bN m n + k) = dot n (basis n e k) (basis n e k)) ∧
      (∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bP m n) → m'.R a = m1.R a) ∧
      ListAt (nz n e K) m'.N)
    (by decide) (by decide) m0 (by rw [N0 0 (by decide), hI.i0])
    (by rw [N0 1 (by decide), hI.i1]) (by rw [N0 23 (by decide), hI.i23])
    (fun k m' v ⟨a, b, c, d⟩ => by
      refine ⟨a, b, c, ?_, fun t ht => ?_⟩
      · simp only [Mem.setN]; rw [Function.update_of_ne (by decide)]; exact d.1
      · simp only [Mem.setN]; rw [Function.update_of_ne (by omega)]; exact d.2 t ht)
    ⟨he, fun k hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ => rfl,
      by simp [ListAt, nz, hm0, Mem.setN]⟩
    (fun K hK m2 hJ hcK hN => by
      obtain ⟨JE, JN, JF, JL⟩ := hJ
      have hI2 : Idx m n m2.N := hI.congr (fun x hx => by rw [hN x (by omega), N0 x (by omega)])
      have len := nz_length (n := n) e K
      -- set N50 := K, N48 := count
      set m2' : Mem := ⟨m2.R, Function.update (Function.update m2.N 50 K) 48 (nz n e K).length⟩
        with hm2'
      have s1 : H (RAM.block [.nadd 50 45 0, .nadd 48 960 0]) m2 (fun m' => m' = m2') 0 := by
        refine (H.block (Q := fun m' => m' = m2') ?_).mono (fun _ h => h)
          (by simp [costs, Op.cost])
        simp only [effs, List.foldl, Op.eff, hm2', hcK, hI2.i0, Nat.add_zero, JL.1,
          Function.update_of_ne (show (960 : ℕ) ≠ 50 by decide),
          Function.update_of_ne (show (0 : ℕ) ≠ 50 by decide)]
      have N2' : ∀ x, x ≠ 50 → x ≠ 48 → m2'.N x = m2.N x := fun x a b => by
        simp only [hm2']; rw [Function.update_of_ne b, Function.update_of_ne a]
      have c50 : m2'.N 50 = K := by simp [hm2']
      have c48 : m2'.N 48 = (nz n e K).length := by simp [hm2']
      have hI2' : Idx m n m2'.N := hI2.congr (fun x hx => N2' x (by omega) (by omega))
      refine (H.seq (r2 := n * (n * 2 + (1 + n * 2)) + (n * 2 + 1)) s1 (fun m' hm' => ?_)).mono
        (fun _ h => h) (by omega)
      rw [hm']
      -- the loop over the nonzero earlier rows
      have inner := H.for_ (c := 49) (bnd := 48) (K := (nz n e K).length)
        (r := n * 2 + (1 + n * 2)) (body := .seq entS gsProj)
        (J := fun t m' => (∀ j < n, m'.R (bE m n + K * n + j)
              = gsL n (basis n e) ((nz n e K).take t) (e K) j) ∧
          (∀ a, ¬ Reg a → (∀ j < n, a ≠ bE m n + K * n + j) → m'.R a = m2.R a) ∧
          ListAt (nz n e K) m'.N ∧ m'.N 50 = K)
        (by decide) (by decide) m2' hI2'.i0 hI2'.i1 c48
        (fun k m' v ⟨a, b, d, f⟩ => by
          refine ⟨a, b, ⟨?_, fun t ht => ?_⟩, ?_⟩
          · simp only [Mem.setN]; rw [Function.update_of_ne (by decide)]; exact d.1
          · simp only [Mem.setN]; rw [Function.update_of_ne (by omega)]; exact d.2 t ht
          · simp only [Mem.setN]; rw [Function.update_of_ne (by decide)]; exact f)
        ⟨fun j hj => by
            show m2.R _ = e K j
            rw [JE K hK j hj, gsOut_ge n e K K le_rfl], fun _ _ _ => rfl,
          by
            refine ⟨⟨by rw [N2' 960 (by decide) (by decide)]; exact JL.1, fun t ht => ?_⟩, c50⟩
            rw [N2' _ (by omega) (by omega)]; exact JL.2 t ht⟩
        (fun t ht m3 ⟨J3E, J3F, J3L, J350⟩ hct hN3 => by
          set L := (nz n e K)[t] with hLdef
          obtain ⟨hLK, _⟩ := nz_mem e K L (List.getElem_mem ht)
          have hLr : L < rows m n := hLK.trans hK
          have hI3 : Idx m n m3.N := hI2'.congr (fun x hx => hN3 x (by omega))
          set m3' : Mem := ⟨m3.R, Function.update (Function.update (Function.update m3.N 55 1000)
            55 (1000 + t)) 51 L⟩ with hm3'
          have s2 : H entS m3 (fun m' => m' = m3') 0 := by
            unfold entS
            refine (H.block (Q := fun m' => m' = m3') ?_).mono (fun _ h => h)
              (by simp [costs, Op.cost])
            have e49 : Function.update m3.N 55 1000 49 = t := by
              rw [Function.update_of_ne (by decide), hct]
            have el : Function.update (Function.update m3.N 55 1000) 55 (1000 + t) (1000 + t)
                = L := by
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact J3L.2 t ht
            simp only [effs, List.foldl, Op.eff, hm3', Function.update_self, e49, el]
          have N3' : ∀ x, x ≠ 55 → x ≠ 51 → m3'.N x = m3.N x := fun x a b => by
            simp only [hm3']
            rw [Function.update_of_ne b, Function.update_of_ne a, Function.update_of_ne a]
          have hI3' : Idx m n m3'.N := hI3.congr (fun x hx => N3' x (by omega) (by omega))
          refine (H.seq (r2 := n * 2 + (1 + n * 2)) s2 (fun m' hm' => ?_)).mono
            (fun _ h => h) (by omega)
          rw [hm']
          have eL : gsOut n e K L = basis n e L := gsOut_lt n e K L hLK
          have other : ∀ j < n, m3.R (bE m n + L * n + j) = gsOut n e K L j := by
            intro j hj
            have := cE L hLr j hj
            rw [J3F _ (by unfold Reg; omega) (fun j' hj' h => ?_), JE L hLr j hj]
            have := (cell_inj' hj hj' (show L * n + j = K * n + j' by omega)).1
            omega
          have hnrm : m3.R (bN m n + L) = dot n (gsOut n e K L) (gsOut n e K L) := by
            rw [J3F _ (by unfold Reg; omega) (fun j' hj' h => by
              have := cE K hK j' hj'; omega), JN L hLK, eL]
          have c50' : m3'.N 50 = K := by
            rw [N3' 50 (by decide) (by decide), J350]
          refine (H_hi (S := gsProj) (by rfl) (gsProj_spec K L hK hLK m3' hI3' c50' (by simp [hm3'])
            (gsL n (basis n e) ((nz n e K).take t) (e K)) (gsOut n e K L) J3E other hnrm)).mono
            (fun m4 ⟨⟨v4, F4, N4⟩, G4⟩ => ?_) le_rfl
          have keep : ∀ x, 900 ≤ x → m4.N x = m3.N x := fun x hx => by
            rw [G4 x hx, N3' x (by omega) (by omega)]
          refine ⟨⟨fun j hj => ?_, fun a ha hne => ?_, ⟨?_, fun s hs => ?_⟩, ?_⟩, fun x hx => ?_⟩
          · rw [v4 j hj, eL, List.take_succ_eq_append_getElem ht]
            simp only [gsL, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hLdef]
          · rw [F4 a ha hne]; exact J3F a ha hne
          · rw [keep 960 (by decide)]; exact J3L.1
          · rw [keep (1000 + s) (by omega)]; exact J3L.2 s hs
          · rw [N4 50 (by decide), c50']
          · rw [N4 x (by omega), N3' x (by omega) (by omega)])
      refine (H.seq (r2 := n * 2 + 1)
        (H_hi (S := forN 49 48 (.seq entS gsProj)) (by rfl)
          (inner.mono (fun _ h => h) (Nat.mul_le_mul_right _ len)))
        (fun m3 ⟨⟨⟨v3, F3, L3, c503⟩, N3⟩, G3⟩ => ?_))
      have hI3 : Idx m n m3.N := hI2'.congr (fun x hx => N3 x (by omega))
      have eK : gsL n (basis n e) ((nz n e K).take (nz n e K).length) (e K) = basis n e K := by
        rw [List.take_length, gsL_nz]
        exact (basis_eq n e K).symm
      refine (H.seq (r2 := 1) (H_hi (S := gsNorm) (by rfl) (gsNorm_spec K hK m3 hI3 c503
        (basis n e K) (fun j hj => by rw [v3 j hj, eK])))
        (fun m4 ⟨⟨v4, F4, N4⟩, G4⟩ => ?_)).mono (fun _ h => h) (by omega)
      have hI4 : Idx m n m4.N := hI3.congr (fun x hx => N4 x (by omega))
      have c504 : m4.N 50 = K := by rw [N4 50 (by decide), c503]
      have L4 : ListAt (nz n e K) m4.N :=
        ⟨by rw [G4 960 (by decide)]; exact L3.1,
          fun t ht => by rw [G4 _ (by omega)]; exact L3.2 t ht⟩
      have N42 : ∀ x ≤ 45, m4.N x = m2.N x := fun x hx => by
        rw [N4 x (by omega), N3 x (by omega), N2' x (by omega) (by omega)]
      have c10 : m4.R 10 = 0 := by
        rw [F4 10 (by unfold Reg; omega) (by omega), F3 10 (by unfold Reg; omega)
          (fun j _ => by omega), JF 10 (by unfold Reg; omega) (by omega), h10]
      -- load the norm
      set R5 := Function.update m4.R 31 (dot n (basis n e K) (basis n e K)) with hR5
      have e22 : Ad.val ⟨22, 0, 0, 50⟩ m4.N = bN m n + K := by
        unfold Ad.val
        simp [hI4.i22, hI4.i0, c504]
      have s5 : H (code [.load 31 ⟨22, 0, 0, 50⟩]) m4
          (fun m5 => m5.R = R5 ∧ (∀ x < 100, m5.N x = m4.N x) ∧ ∀ x, 900 ≤ x → m5.N x = m4.N x)
          0 := by
        have s6 : H (code [.load 31 ⟨22, 0, 0, 50⟩]) m4
            (fun m5 => m5.R = R5 ∧ ∀ x < 100, m5.N x = m4.N x) 0 := by
          refine H_codeK (c := 50) (by simp [RI.ok, Ad.ok]) hI4.i0 hI4.i1
            (by simp [cost, RI.cost]) (by decide) (fun m5 R5' N5 => ⟨?_, N5⟩)
          rw [R5']
          simp only [run, List.foldl, RI.sem, e22, v4, hR5]
        exact (H_hi (S := code [.load 31 ⟨22, 0, 0, 50⟩]) (by rfl) s6).mono
          (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
      refine (H.seq (r2 := 1) s5 (fun m5 ⟨e5, N5, G5⟩ => ?_)).mono (fun _ h => h) (by omega)
      have final : ∀ m6 : Mem, m6.R = R5 → ListAt (nz n e (K + 1)) m6.N →
          (∀ x ≤ 45, m6.N x = m2.N x) →
          (Emem m n m6.R (gsOut n e (K + 1)) ∧
            (∀ k < K + 1, m6.R (bN m n + k) = dot n (basis n e k) (basis n e k)) ∧
            (∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bP m n) → m6.R a = m1.R a) ∧
            ListAt (nz n e (K + 1)) m6.N) ∧ ∀ x ≤ 45, m6.N x = m2.N x := by
        intro m6 e6 l6 n6
        have R6 : ∀ a, a ≠ 31 → m6.R a = m4.R a := fun a ha => by
          rw [e6, hR5, Function.update_of_ne ha]
        refine ⟨⟨?_, ?_, ?_, l6⟩, n6⟩
        · intro k hk j hj
          have h1 := cE k hk j hj
          rw [R6 _ (by omega), F4 _ (by unfold Reg; omega) (by omega)]
          by_cases h : k = K
          · subst h
            rw [v3 j hj, eK]
            simp [gsOut, basis]
          · rw [F3 _ (by unfold Reg; omega) (fun j' hj' e' =>
              h (cell_inj' hj hj' (show k * n + j = K * n + j' by omega)).1), JE k hk j hj]
            simp only [gsOut]
            rw [Function.update_of_ne h]
        · intro k hk
          rw [R6 _ (by omega)]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
          · rw [F4 _ (by unfold Reg; omega) (by omega),
              F3 _ (by unfold Reg; omega) (fun j' hj' e' => by
                have := cE K hK j' hj'; omega), JN k h]
          · subst h; exact v4
        · intro a ha hne
          rw [R6 a (by unfold Reg at ha; omega), F4 a ha (by omega), F3 a ha (fun j hj e' => by
            have := cE K hK j hj; omega), JF a ha hne]
      have L5 : ListAt (nz n e K) m5.N :=
        ⟨by rw [G5 960 (by decide)]; exact L4.1,
          fun t ht => by rw [G5 _ (by omega)]; exact L4.2 t ht⟩
      have z5 : m5.N 0 < m5.N 1 := by
        rw [N5 0 (by decide), N5 1 (by decide), hI4.i0, hI4.i1]; exact Nat.one_pos
      have N52 : ∀ x ≤ 45, m5.N x = m2.N x := fun x hx => by rw [N5 x (by omega), N42 x hx]
      have v10 : m5.R 10 = 0 := by rw [e5, hR5, Function.update_of_ne (by decide), c10]
      have v31 : m5.R 31 = dot n (basis n e K) (basis n e K) := by
        rw [e5, hR5, Function.update_self]
      have dnn : 0 ≤ dot n (basis n e K) (basis n e K) :=
        sum_nonneg fun _ _ => mul_self_nonneg _
      refine (H.ite (r := 0) (fun hc => ?_) (fun hc => ?_)).mono (fun _ h => h)
        (by simp [Cond.cost])
      · have hpos : dot n (basis n e K) (basis n e K) ≠ 0 := by
          simp only [Cond.holds, v10, v31] at hc; exact hc.ne'
        have c5_50 : m5.N 50 = K := by rw [N5 50 (by decide), c504]
        have c5_1 : m5.N 1 = 1 := by rw [N5 1 (by decide), hI4.i1]
        set len' := (nz n e K).length with hlen
        set N6 := Function.update (Function.update (Function.update (Function.update m5.N 55 1000)
          55 (1000 + len')) (1000 + len') K) 960 (len' + 1) with hN6
        unfold pushS
        refine (H.block (Q := fun m6 => m6.R = m5.R ∧ m6.N = N6) ?_).mono
          (fun m6 ⟨a, b⟩ => final m6 (a.trans e5) ?_ ?_) (by simp [costs, Op.cost])
        · have a1 : Function.update m5.N 55 1000 960 = len' := by
            rw [Function.update_of_ne (by decide), L5.1]
          have a2 : Function.update (Function.update m5.N 55 1000) 55 (1000 + len') 50 = K := by
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), c5_50]
          have a3 : Function.update (Function.update (Function.update m5.N 55 1000) 55
              (1000 + len')) (1000 + len') K 960 = len' := by
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by decide), a1]
          have a4 : Function.update (Function.update (Function.update m5.N 55 1000) 55
              (1000 + len')) (1000 + len') K 1 = 1 := by
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), c5_1]
          refine ⟨rfl, ?_⟩
          simp only [effs, List.foldl, Op.eff, Function.update_self, a1, a2, a3, a4, hN6]
        · have esucc : nz n e (K + 1) = nz n e K ++ [K] := by
            rw [nz_succ, if_pos hpos]
          rw [esucc, b]
          refine ⟨?_, fun t ht => ?_⟩
          · rw [hN6, Function.update_self]; simp [hlen]
          · rw [hN6, Function.update_of_ne (by omega)]
            rw [List.length_append, List.length_singleton] at ht
            rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), List.getElem_append_left h]
              exact L5.2 t h
            · subst h
              rw [Function.update_self, List.getElem_append_right le_rfl]
              simp
        · intro x hx
          rw [b, hN6, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), N52 x hx]
      · have hz : ¬ dot n (basis n e K) (basis n e K) ≠ 0 := by
          simp only [Cond.holds, v10, v31] at hc
          exact fun h => hc (lt_of_le_of_ne dnn h.symm)
        refine H.skip ⟨final m5 e5 ?_ N52, z5⟩
        rw [nz_succ, if_neg hz, List.append_nil]
        exact L5)
  refine main.mono (fun m2 ⟨⟨a, b, c, _⟩, d⟩ => ⟨a, b, c, fun x hx => ?_⟩) le_rfl
  rw [d x (by omega), N0 x (by omega)]

end VecBalPoly.Dev.P23G
end

section
set_option autoImplicit false
set_option linter.all false

/-! Lemma 2.1 with the sharp operation bound `O((mn² + n³ + m) log(2+m+n))`. -/

namespace VecBalPoly.Dev.L21

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P VecBalPoly.Dev.Reloc MatMulTimeLP Finset
  Matrix

open Classical

variable {m n : ℕ}
variable {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n}

def g1s : Stmt :=
  .seq decode (.seq idxS (.seq conS (.seq zeroIf (.seq rowsS (.seq P23G.gsS' pqS)))))

def g1sCost (m n : ℕ) : ℕ :=
  (10 * (m + n) + 30) + (0 + (4 + ((n * 1 + (n * (n * 0) + n * 0) + 0)
    + (rowsCost m n + (P23G.gsCost' m n + pqCost m n)))))

lemma g1s_spec (hn : 17 ≤ n) (m0 : Mem) (h0 : m0.R 0 = m) (h1 : m0.R 1 = n)
    (h101 : m0.R 101 = n) (hinp : Inp3 A st m0.R)
    (hD : m ≠ 0 → Approx A st (fun j => m0.R (bg m n + j))
      (Matrix.of fun j k : Fin n => m0.R (bH m n + j * n + k))) :
    H g1s m0 (fun m' => Idx m n m'.N ∧ m'.R 10 = 0 ∧ m'.R 11 = 1 ∧ m'.R 17 = 2 ∧
      ∃ (g : Fin n → ℝ) (Hm : Matrix (Fin n) (Fin n) ℝ), Approx A st g Hm ∧
        (∀ j l : Fin n, m'.R (bP m n + j * n + l) = Pmat A st g j l) ∧
        (∀ j l : Fin n, m'.R (bQ m n + j * n + l) = Qm A st g Hm j l)) (g1sCost m n) := by
  have bs := bases m n
  have bsH : bH m n = bg m n + n := rfl
  have bsQ : bQ m n = bH m n + n * n := rfl
  have bsx : bV m n = bx m n + n := rfl
  have bsN : bN m n = bE m n + rows m n * n := rfl
  have bsP : bP m n = bN m n + rows m n := rfl
  have bsM : bM m n = bP m n + n * n := rfl
  have bsz : bz m n = bQ m n + n * n := rfl
  unfold g1s g1sCost
  refine H.seq (decode_spec m n (by omega) m0 h0 h1) (fun m1 ⟨z1, o1, a2, a3, F1⟩ => ?_)
  refine H.seq (idxS_spec m n m1 z1 o1 a2 a3) (fun m2 ⟨hI2, R2⟩ => ?_)
  have F2 : ∀ a, 2 ≤ a → m2.R a = m0.R a := fun a ha => by
    rw [R2, F1 a (by omega) (by omega)]
  refine H.seq (conS_spec n m2 (by rw [F2 101 (by omega), h101])) (fun m3 ⟨hC3, F3, N3⟩ => ?_)
  have hI3 : Idx m n m3.N := hI2.congr N3
  have F3' : ∀ a, 100 ≤ a → m3.R a = m0.R a := fun a ha => by
    rw [F3 a (by omega), F2 a (by omega)]
  have hinp3 : Inp3 A st m3.R := by
    obtain ⟨a, x, V, T, c, r⟩ := hinp
    refine ⟨fun i j => by rw [F3' _ (by omega), a], fun j => by rw [F3' _ (by omega), x],
      fun j => by rw [F3' _ (by omega), V], fun i j => by rw [F3' _ (by omega), T],
      fun i => by rw [F3' _ (by omega), c], fun i => by rw [F3' _ (by omega), r]⟩
  have hB3 : Base A st m3.R := ⟨hinp3, hC3⟩
  -- the case without rows
  have Z : H zeroIf m3 (fun m4 => Idx m n m4.N ∧ Base A st m4.R ∧
      ∃ (g : Fin n → ℝ) (Hm : Matrix (Fin n) (Fin n) ℝ), Approx A st g Hm ∧
        (∀ j : Fin n, m4.R (bg m n + j) = g j) ∧
        (∀ j k : Fin n, m4.R (bH m n + j * n + k) = Hm j k))
      (n * 1 + (n * (n * 0) + n * 0) + 0) := by
    unfold zeroIf
    refine (H.ite (r := n * 1 + (n * (n * 0) + n * 0)) (fun h => ?_) (fun h => ?_)).mono
      (fun _ h => h) (by simp [Cond.cost])
    · have hm : m = 0 := by
        simp only [Cond.holds, hI3.i2, hI3.i1] at h; omega
      refine (zeroS_spec m n m3 hI3 hC3).mono (fun m4 ⟨vg, vH, F, N⟩ => ?_) le_rfl
      have hI4 : Idx m n m4.N := hI3.congr N
      have hB4 : Base A st m4.R := hB3.congr (fun a ha => F a (by unfold Reg; omega) (by omega))
      have xv : ∀ j : Fin n, m3.R (bx m n + j) = st.x j := fun j => hB3.inp.x j
      have ap : Approx A st (fun j => -2 * eta n * st.x j)
          (Matrix.of fun j k : Fin n => if j = k then -2 * eta n else 0) := by
        subst hm
        exact approx_zero A st hn
      refine ⟨hI4, hB4, _, _, ap, fun j => ?_, fun j k => ?_⟩
      · rw [vg j j.isLt, xv]
      · rw [vH j j.isLt k k.isLt, Matrix.of_apply]
        simp only [Fin.ext_iff]
    · have hm : m ≠ 0 := by
        simp only [Cond.holds, hI3.i2, hI3.i1] at h; omega
      refine H.skip ⟨⟨hI3, hB3, _, _, hD hm, fun j => ?_, fun j k => ?_⟩,
        by rw [hI3.i0, hI3.i1]; exact Nat.one_pos⟩
      · have := j.isLt
        rw [F3' _ (by omega)]
      · rw [F3' _ (by omega), Matrix.of_apply]
  refine H.seq Z (fun m4 ⟨hI4, hB4, g, Hm, ap, vg, vH⟩ => ?_)
  refine H.seq (rowsS_spec m4 hI4 hB4 g vg) (fun m5 ⟨E5, F5, N5⟩ => ?_)
  have hI5 : Idx m n m5.N := hI4.congr (fun x hx => N5 x (by omega))
  have c10 : m5.R 10 = 0 := by
    rw [F5 10 (by unfold Reg; omega) (by omega)]
    exact hB4.con.c0
  refine H.seq (P23G.gsS'_spec m5 hI5 c10 _ E5) (fun m6 ⟨E6, V6, F6, N6⟩ => ?_)
  have hI6 : Idx m n m6.N := hI5.congr (fun x hx => N6 x (by omega))
  have F64 : ∀ a, ¬ Reg a → ¬ (bE m n ≤ a ∧ a < bP m n) → m6.R a = m4.R a := fun a ha hne => by
    rw [F6 a ha hne, F5 a ha (by omega)]
  have hB6 : Base A st m6.R := hB4.congr (fun a ha => F64 a (by unfold Reg; omega) (by omega))
  have H6 : ∀ j k : Fin n, m6.R (bH m n + j * n + k) = Hm j k := fun j k => by
    have := cell_lt' j.isLt k.isLt
    rw [F64 _ (by unfold Reg; omega) (by omega), vH]
  refine (pqS_spec (A := A) (st := st) m6 hI6 hB6.con (fun j => hB6.inp.V j) g Hm H6 E6 V6).mono
    (fun m7 ⟨vP, vQ, F7, N7⟩ => ?_) le_rfl
  have hI7 : Idx m n m7.N := hI6.congr (fun x hx => N7 x (by omega))
  have F7' : ∀ a, 10 ≤ a → a < 20 → m7.R a = m6.R a := fun a h1 h2 =>
    F7 a (by unfold Reg; omega) (by omega) (by omega)
  exact ⟨hI7, by rw [F7' 10 (by omega) (by omega), hB6.con.c0],
    by rw [F7' 11 (by omega) (by omega), hB6.con.c1],
    by rw [F7' 17 (by omega) (by omega), hB6.con.c2], g, Hm, ap, vP, vQ⟩

lemma fragDs_spec (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hn : 17 ≤ n) (h : Mem)
    (hm : Mid A st h) :
    FH (reloc 3 1002 (RAM.prog g1s)) h (fun h' => ∃ v g Hm, GM A st h' v g Hm) (g1sCost m n) := by
  set v : Mem := ⟨fun i => h.R (4 * i + 3), fun i => h.N (3 * i + 1002)⟩ with hv
  have hL : 2 ≤ ell m n := by unfold ell; omega
  have inp : ∀ k, k < ell m n → v.R (100 + k) = (inputL A st (epsA n)).getD k 0 := by
    intro k hk
    show h.R (4 * (100 + k) + 3) = _
    rw [← hm.r3 k hk]
    congr 1
    omega
  have bx_e : bx m n = 102 + m * n := rfl
  have bV_e : bV m n = bx m n + n := rfl
  have bT_e : bT m n = bV m n + n := rfl
  have bc_e : bc m n = bT m n + m * n := rfl
  have br_e : br m n = bc m n + m := rfl
  have ell_e : ell m n = 2 + 2 * (m * n) + 2 * n + 2 * m := rfl
  have v101 : v.R 101 = n := by
    have := inp 1 (by omega)
    rw [in_n] at this
    exact this
  have hinp : Inp3 A st v.R := by
    refine ⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · have hij := cell_lt'' i.isLt j.isLt
      rw [show 102 + (i : ℕ) * n + j = 100 + (2 + (i * n + j)) by omega, inp _ (by omega)]
      exact in_A A st _ i j
    · have := j.isLt
      rw [show bx m n + (j : ℕ) = 100 + (2 + m * n + j) by omega, inp _ (by omega)]
      exact in_x A st _ j
    · have := j.isLt
      rw [show bV m n + (j : ℕ) = 100 + (2 + m * n + n + j) by omega, inp _ (by omega)]
      exact in_V A st _ j
    · have hij := cell_lt'' i.isLt j.isLt
      rw [show bT m n + (i : ℕ) * n + j = 100 + (2 + m * n + n + n + (i * n + j)) by omega,
        inp _ (by omega)]
      exact in_T A st _ i j
    · have := i.isLt
      rw [show bc m n + (i : ℕ) = 100 + (2 + m * n + n + n + m * n + i) by omega,
        inp _ (by omega)]
      exact in_c A st _ i
    · have := i.isLt
      rw [show br m n + (i : ℕ) = 100 + (2 + m * n + n + n + m * n + m + i) by omega,
        inp _ (by omega)]
      exact in_r A st _ i
  have s := g1s_spec (A := A) (st := st) hn v hm.h3 hm.h7 v101 hinp hm.hD
  have bb := FH_sub (br := 3) (cr := 1002) (by decide) (by decide) s h
    ⟨fun _ => rfl, fun _ => rfl⟩ hm.hn.i0 hm.hn.i1
  refine bb.mono (fun h' ⟨v', ⟨hI, c10, c11, c17, g, Hm, app, hP, hQ⟩, sim, F⟩ => ?_) le_rfl
  refine ⟨v', g, Hm, hm.hn.congr (fun x hx => F.N x (by omega) (by omega) (fun i => by omega)),
    fun i => ?_, fun i => ?_, sim, hI, c10, c11, c17, app, hP, hQ⟩
  · rw [F.N _ (by omega) (by omega) (fun j => by omega), hm.z2]
  · rw [F.R _ (by omega), hm.r2]

noncomputable def frags (P1 P2 : Program) : Frag :=
  (Frag.ofStmt prepS).seq ((fragB P1).seq ((reloc 3 1002 (RAM.prog g1s)).seq
    ((Frag.ofStmt phaseE).seq ((reloc 2 1001 P2).seq ((Frag.ofStmt (copyL 3 gOps)).seq
      ((reloc 3 1002 (RAM.prog g2)).seq (Frag.ofStmt (copyL 3 iOps))))))))

def totals (m n B1 R2 : ℕ) : ℕ :=
  (10 * (m + n) + 30 + (m + n + 4)) + (B1 + (g1sCost m n + (n + (R2 + (0 + (g2Cost n + 0))))))

lemma frags_spec {P1 P2 : Program} (hP1 : Admissible P1) (hP2 : Admissible P2)
    (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hcl : IsClean A st)
    (hcard : K < (st.V.card : ℝ)) (hL : L A st ≤ 2) (hn : 17 ≤ n) {B1 R2 : ℕ}
    (h1 : D1Run P1 A st B1) (h2 : D2Run P2 n R2) :
    FH (frags P1 P2) ⟨fun i => (stateLayout A st).getD i 0, fun _ => 0⟩
      (fun h' => GoodDir A st (fun j => h'.R (ell m n + j))) (totals m n B1 R2) := by
  unfold frags totals
  refine FH.seq (FH_ofH (prep_spec A st hn)) (fun a hp => ?_)
  refine FH.seq (fragB_spec hP1 A st h1 a hp) (fun b hb => ?_)
  refine FH.seq (fragDs_spec A st hn b hb) (fun c hc => ?_)
  obtain ⟨v, g, Hm, G⟩ := hc
  obtain ⟨hsym, heig, hneg⟩ := good_dir A st g Hm hn hcl hcard hL G.app
  have hQc : ∀ j l : Fin n, c.R (4 * (bQ m n + j * n + l) + 3) = Qm A st g Hm j l :=
    fun j l => by rw [G.sim.R, G.hQ]
  refine FH.seq (FH_ofH (phaseE_spec (m := m) (Qm A st g Hm) c G.hn (by omega) G.r2 hQc))
    (fun d ⟨d2, d3, dn, dhi⟩ => ?_)
  obtain ⟨t2, ht2, hr2, hz⟩ := h2 _ hsym heig
  have dz : ∀ i, d.N (3 * i + 1001) = 0 := fun i => by rw [dhi _ (by omega), G.z2]
  have bb := FH_reloc_halts (br := 2) (cr := 1001) (by decide) (by decide) hP2 ht2 hr2 d d2 dz
    dn.i0 dn.i1
  refine FH.seq bb (fun e ⟨e2, F⟩ => ?_)
  have en : HN m n e.N :=
    dn.congr (fun x hx => F.N x (by omega) (by omega) (fun i => by omega))
  refine FH.seq (FH_ofH (phaseG_spec e en)) (fun f ⟨f1, f2, fn, fhi⟩ => ?_)
  set z := outputAt P2 ([(n : ℝ)] ++ matToList (Qm A st g Hm)) (fun _ => (0, 0)) t2 n with hzdef
  have h0 := (hneg z hz).1
  have vN : ∀ i, f.N (3 * i + 1002) = v.N i := fun i => by
    rw [fhi _ (by omega), F.N _ (by omega) (by omega) (fun j => by omega), dhi _ (by omega),
      G.sim.N]
  set w : Mem := ⟨fun i => f.R (4 * i + 3), v.N⟩ with hw
  have bs := bases m n
  have bzh : bh m n = bz m n + n := rfl
  have same : ∀ i, (∀ l < n, i ≠ bz m n + l) → w.R i = v.R i := fun i hi => by
    show f.R (4 * i + 3) = _
    rw [f2 i hi, F.R _ (by omega), d3, G.sim.R]
  have low : ∀ i, i < 100 → w.R i = v.R i := fun i hi =>
    same i (fun l _ => by omega)
  have wP : ∀ j l : Fin n, w.R (bP m n + j * n + l) = Pmat A st g j l := fun j l => by
    rw [same _ (fun x hx => by omega), G.hP]
  have wz : ∀ l : Fin n, w.R (bz m n + l) = z l := fun l => by
    have hl := l.isLt
    show f.R (4 * (bz m n + l) + 3) = _
    rw [f1 l hl, e2, hzdef]
    unfold outputAt
    have len : ([(n : ℝ)] ++ matToList (Qm A st g Hm)).length = 1 + n * n := by
      rw [List.length_append, length_matToList]; simp
    rw [len]
  have s := g2_spec (m := m) (n := n) w G.idx (by rw [low 10 (by omega), G.c10])
    (by rw [low 11 (by omega), G.c11]) (by rw [low 17 (by omega), G.c17]) (Pmat A st g) z wP wz h0
  have bb2 := FH_sub (br := 3) (cr := 1002) (by decide) (by decide) s f
    ⟨fun _ => rfl, vN⟩ fn.i0 fn.i1
  refine FH.seq bb2 (fun k ⟨w', ⟨hv, cst, hc0, heq, hlo, hhi, hcells⟩, sim, F2⟩ => ?_)
  have kn : HN m n k.N :=
    fn.congr (fun x hx => F2.N x (by omega) (by omega) (fun i => by omega))
  refine FH_ofH ((phaseI_spec k kn).mono (fun p hp => ?_) le_rfl)
  have good := (hneg z hz).2 hv cst hc0 heq hlo hhi
  have e : (fun j : Fin n => p.R (ell m n + j)) = hv := by
    funext j
    rw [hp j j.isLt, sim.R, hcells]
  rw [e]
  exact good

/-! ### Cost bounds -/

lemma g1sCost_le (m n : ℕ) (hn : 1 ≤ n) : g1sCost m n ≤ 1000 * (m * n ^ 2 + n ^ 3 + m) := by
  obtain ⟨a, ha⟩ : ∃ a, a = m * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = n ^ 3 := ⟨_, rfl⟩
  have n2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
  have n3 : n ^ 2 ≤ b := hb ▸ Nat.pow_le_pow_right hn (by decide)
  have b1 : 1 ≤ b := hb ▸ Nat.one_le_pow _ _ hn
  have mn : m * n ≤ a := ha ▸ Nat.mul_le_mul_left _ n2
  have mm : m ≤ m * n := Nat.le_mul_of_pos_right m hn
  have e1 : rowsCost m n = 41 * (m * n) + 23 * m + 2 * n := by unfold rowsCost; ring
  have e2 : P23G.gsCost' m n = 12 * (m * n ^ 2) + 9 * (m * n) + 3 * m + 4 * n ^ 3 + 7 * n ^ 2
      + 4 * n + 1 := by unfold P23G.gsCost' rows; ring
  have e3 : pqCost m n = 9 * (m * n ^ 2) + 9 * n ^ 3 + 7 * n ^ 2 + 2 * n := by
    unfold pqCost rows; ring
  unfold g1sCost
  rw [e1, e2, e3]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  rw [← ha, ← hb]
  clear e1 e2 e3 ha hb
  omega

lemma g2Cost_le' (n : ℕ) (hn : 1 ≤ n) : g2Cost n ≤ 20 * n ^ 3 := by
  have n1 : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
  have n2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by decide)
  have b1 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have e : g2Cost n = 5 * n ^ 2 + 8 * n + 1 := by unfold g2Cost hCost; ring
  rw [e]
  clear e
  omega

lemma totals_le (m n B1 c2 : ℕ) (hn : 1 ≤ n) :
    totals m n B1 (c2 * n ^ 3) ≤ B1 + (2000 + c2) * (m * n ^ 2 + n ^ 3 + m) := by
  have a := g1sCost_le m n hn
  have b := g2Cost_le' n hn
  have n1 : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
  have b1 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have q : c2 * n ^ 3 ≤ c2 * (m * n ^ 2 + n ^ 3 + m) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul]
  unfold totals
  clear * - a b n1 b1 q
  generalize c2 * n ^ 3 = x at *
  generalize c2 * (m * n ^ 2 + n ^ 3 + m) = y at *
  generalize g1sCost m n = g1 at *
  generalize g2Cost n = g2 at *
  generalize m * n ^ 2 = z at *
  generalize n ^ 3 = w at *
  omega

lemma one_le_log (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : 1 ≤ Real.log (2 + m + n) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith

lemma d1_log (m n : ℕ) (hm : 1 ≤ m) (hn : 17 ≤ n) :
    0 ≤ Real.log (2 * m * n / epsA n) ∧
      Real.log (2 * m * n / epsA n) ≤ 51 * Real.log (2 + m + n) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have earg : 2 * (m : ℝ) * n / epsA n = 2 ^ 45 * (m : ℝ) * (n : ℝ) ^ 5 := by
    rw [(eps_facts hn).2.2.2.2]
    field_simp
    ring
  have l1 := one_le_log m n hm (by omega)
  have lm : Real.log m ≤ Real.log (2 + m + n) := Real.log_le_log (by linarith) (by linarith)
  have ln : Real.log n ≤ Real.log (2 + m + n) := Real.log_le_log (by linarith) (by linarith)
  have l2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have e : Real.log (2 * m * n / epsA n)
      = 45 * Real.log 2 + Real.log m + 5 * Real.log n := by
    rw [earg, Real.log_mul (by positivity) (pow_ne_zero _ (by linarith)),
      Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have z2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have zm : 0 ≤ Real.log m := Real.log_nonneg hm'
  have zn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  rw [e]
  constructor
  · linarith
  · linarith

end VecBalPoly.Dev.L21

namespace VecBalPoly.Dev.P23

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.Reloc MatMulTimeLP VecBalPoly.Dev.L21

theorem call21 : ∃ P : Program, Admissible P ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n), 1 ≤ m → IsClean A st →
      K < (st.V.card : ℝ) → L A st ≤ 2 → (∀ i σ, IsMedium A st i → u A st i σ ≤ 0) →
      ∀ ω : Tape, ∃ t : ℕ, HaltsAt P (stateLayout A st) ω t ∧
        (realOps P (stateLayout A st) ω t : ℝ)
          ≤ C * ((m : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) ^ 3 + m) * Real.log (2 + m + n) ∧
        GoodDir A st (outputAt P (stateLayout A st) ω t n) := by
  obtain ⟨P1, hP1, C1, h1⟩ := lemma_D_1
  obtain ⟨P2, hP2, C2, h2⟩ := lemma_D_2
  refine ⟨(frags P1 P2).prog, Frag.prog_admissible _,
    52 * |C1| + 2000 + ⌈|C2|⌉₊, by positivity, ?_⟩
  intro m n A st hm hcl hcard hL hmed ω
  have hn : 17 ≤ n := by
    have h16 : (16 : ℝ) < st.V.card := by
      unfold K at hcard; exact hcard
    have h16' : 16 < st.V.card := by exact_mod_cast h16
    have := st.V.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (17 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨lg0, lg1⟩ := d1_log m n hm hn
  set E : ℝ := (m : ℝ) * (n : ℝ) ^ 2 + ((n : ℝ) ^ 3 + m) * Real.log (2 * m * n / epsA n) with hE
  have E0 : 0 ≤ E := by
    have : 0 ≤ ((n : ℝ) ^ 3 + m) * Real.log (2 * m * n / epsA n) :=
      mul_nonneg (by positivity) lg0
    positivity
  set B1 := ⌊|C1| * E⌋₊ with hB1
  have d1 : D1Run P1 A st B1 := by
    intro hm0
    obtain ⟨e1, e2, _⟩ := eps_facts hn
    obtain ⟨t, ht, hr, hsym, hg, hH⟩ :=
      h1 m n hm0 A st (epsA n) hcl hcard hL hmed e1 e2 (fun _ => (0, 0))
    refine ⟨t, ht, ?_, ⟨hsym, hg, hH⟩⟩
    exact Nat.le_floor (hr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) E0))
  have d2 : D2Run P2 n (⌈|C2|⌉₊ * n ^ 3) := by
    intro Q hs he
    obtain ⟨t, ht, hr, hz⟩ := h2 n Q hs he (fun _ => (0, 0))
    refine ⟨t, ht, ?_, hz⟩
    have : (realOps P2 ([(n : ℝ)] ++ matToList Q) (fun _ => (0, 0)) t : ℝ)
        ≤ (⌈|C2|⌉₊ : ℝ) * (n : ℝ) ^ 3 :=
      hr.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Nat.le_ceil _))
        (by positivity))
    exact_mod_cast this
  have main := frags_spec hP1 hP2 A st hcl hcard hL hn d1 d2
  obtain ⟨t, m', ht, hr, hR, hq⟩ := FH.run_prog main ω
  refine ⟨t, ht, ?_, ?_⟩
  · have hr' := hr.trans (totals_le m n B1 ⌈|C2|⌉₊ (by omega))
    have hr'' : (realOps (frags P1 P2).prog (stateLayout A st) ω t : ℝ)
        ≤ (B1 : ℝ) + (2000 + (⌈|C2|⌉₊ : ℝ)) * ((m : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) ^ 3 + m) := by
      exact_mod_cast hr'
    set Z : ℝ := (m : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) ^ 3 + m with hZ
    set l := Real.log (2 + m + n) with hl
    have l1 : 1 ≤ l := one_le_log m n hm (by omega)
    have Z0 : 0 ≤ Z := by positivity
    have EZ : E ≤ 52 * (Z * l) := by
      have a : (m : ℝ) * (n : ℝ) ^ 2 ≤ Z * l := by
        have a1 : (m : ℝ) * (n : ℝ) ^ 2 ≤ Z := by
          have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
          rw [hZ]; linarith
        exact a1.trans (le_mul_of_one_le_right Z0 l1)
      have b : ((n : ℝ) ^ 3 + m) * Real.log (2 * m * n / epsA n) ≤ Z * (51 * l) := by
        refine mul_le_mul ?_ lg1 lg0 Z0
        have : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ 2 := by positivity
        rw [hZ]; linarith
      rw [hE]; linarith
    have b1 : (B1 : ℝ) ≤ |C1| * (52 * (Z * l)) :=
      (Nat.floor_le (mul_nonneg (abs_nonneg _) E0)).trans
        (mul_le_mul_of_nonneg_left EZ (abs_nonneg _))
    have b2 : (2000 + (⌈|C2|⌉₊ : ℝ)) * Z ≤ (2000 + (⌈|C2|⌉₊ : ℝ)) * (Z * l) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right Z0 l1) (by positivity)
    refine hr''.trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    ring
  · have len : (stateLayout A st).length = ell m n := (getD_state A st 0).1
    have e : outputAt (frags P1 P2).prog (stateLayout A st) ω t n
        = fun j : Fin n => m'.R (ell m n + j) := by
      funext j
      unfold outputAt
      rw [len, hR]
    rw [e]
    exact hq

end VecBalPoly.Dev.P23
end

section
set_option autoImplicit false
set_option linter.all false

/-!
Tracked relocation: as `Reloc`, but index cell `902` accumulates the addresses of the dynamic
stores, which bounds the part of the virtual memory that a call has touched.  Also a `while`
loop on fragments.
-/

namespace VecBalPoly.Dev.P23

open VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.Reloc MatMulTimeLP

/-! ### While loops of fragments -/

noncomputable def floop (c : Cond) (F : Frag) : Frag where
  size := F.size + 3
  code := fun off => [c.instr (off + 2)] ++ ([Instr.nblt 0 1 (off + 2 + F.size + 1)] ++
    (F.code (off + 2) ++ [Instr.nblt 0 1 off]))
  len := fun off => by simp [F.len]
  adm := fun off i hi => by
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with h | h | h | h
    · subst h; exact cond_admissible _ _
    · subst h; simp [InstrAdmissible]
    · exact F.adm _ i h
    · subst h; simp [InstrAdmissible]

/-- The loop rule: `I k m` is the invariant, with `k ≤ M` the number of iterations done. -/
theorem FH_loop {c : Cond} {F : Frag} (I : ℕ → Mem → Prop) (M r : ℕ)
    (hjump : ∀ k m, I k m → m.N 0 < m.N 1)
    (hbody : ∀ k m, I k m → c.holds m → k < M ∧ FH F m (I (k + 1)) r)
    (m : Mem) (hI : I 0 m) :
    FH (floop c F) m (fun m' => ∃ k, I k m' ∧ ¬ c.holds m') (M * (r + c.cost) + c.cost) := by
  intro P off hc0
  have key : ∀ d k, M - k = d → k ≤ M → ∀ m : Mem, I k m →
      ∃ (m' : Mem) (t kk : ℕ), Run P ⟨off, m.R, m.N⟩ t kk ⟨off + (floop c F).size, m'.R, m'.N⟩ ∧
        kk ≤ d * (r + c.cost) + c.cost ∧ ∃ k, I k m' ∧ ¬ c.holds m' := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k hd hk m hI
      have hc : CodeAt P off ([c.instr (off + 2)] ++ ([Instr.nblt 0 1 (off + 2 + F.size + 1)] ++
          (F.code (off + 2) ++ [Instr.nblt 0 1 off]))) := hc0
      have e : off + 2 + F.size + 1 = off + (floop c F).size := by
        simp only [floop]; omega
      by_cases h : c.holds m
      · obtain ⟨hkM, hF⟩ := hbody k m hI h
        have h0 := run_cond_true c m hc.head h
        have hb : CodeAt P (off + 2) (F.code (off + 2)) := hc.tail.tail.left
        obtain ⟨m1, t1, k1, h1, le1, q1⟩ := hF P _ hb
        have hj' := hc.tail.tail.right
        rw [F.len] at hj'
        have h2 := run_jump m1 (CodeAt.head (l := []) (by simpa using hj')) (hjump _ _ q1)
        obtain ⟨m2, t2, k2, h3, le2, q2⟩ := ih (M - (k + 1)) (by omega) (k + 1) rfl hkM m1 q1
        refine ⟨m2, _, _, ((h0.trans h1).trans h2).trans h3, ?_, q2⟩
        have : d = (M - (k + 1)) + 1 := by omega
        rw [this, Nat.add_one_mul]
        omega
      · have h0 := run_cond_false c m hc.head h
        have h1 := run_jump m hc.tail.head (hjump _ _ hI)
        rw [e] at h1
        refine ⟨m, _, _, h0.trans h1, ?_, k, hI, h⟩
        omega
  obtain ⟨m', t, kk, h1, h2, h3⟩ := key M 0 (by omega) (Nat.zero_le _) m hI
  exact ⟨m', t, kk, h1, h2, h3⟩

/-! ### Tracked translation -/

def extra (cr : ℕ) : Instr → Op
  | .rstore i _ => .nadd 902 902 (3 * i + cr)
  | .nstore i _ => .nadd 902 902 (3 * i + cr)
  | _ => .nconst 903 0

noncomputable def blk6 (br cr : ℕ) (T : ℕ → ℕ) (E : ℕ) (ins : Instr) : List Instr :=
  [(extra cr ins).toInstr] ++ blk br cr T E ins

lemma blk6_length (br cr : ℕ) (T : ℕ → ℕ) (E : ℕ) (ins : Instr) :
    (blk6 br cr T E ins).length = 6 := by
  unfold blk6; rw [List.length_append, blk_length]; rfl

lemma blk6_adm (br cr : ℕ) (T : ℕ → ℕ) (E : ℕ) (ins : Instr) :
    Admissible (blk6 br cr T E ins) := by
  intro i hi
  rcases List.mem_append.1 hi with h | h
  · rw [List.mem_singleton] at h; subst h; exact op_admissible _
  · exact blk_adm _ _ _ _ _ i h

def tgt6 (off len l : ℕ) : ℕ := off + 6 * min l len

noncomputable def rcode6 (br cr : ℕ) (P : Program) (off : ℕ) : Program :=
  P.flatMap (blk6 br cr (tgt6 off P.length) (off + 6 * P.length))

lemma flatMap_len6 (f : Instr → List Instr) (hf : ∀ i, (f i).length = 6) (l : List Instr) :
    (l.flatMap f).length = 6 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, hf, ih]; omega

noncomputable def reloc6 (br cr : ℕ) (P : Program) : Frag where
  size := 6 * P.length
  code := rcode6 br cr P
  len := fun off => flatMap_len6 _ (fun i => blk6_length _ _ _ _ i) P
  adm := fun off i hi => by
    obtain ⟨a, _, h⟩ := List.mem_flatMap.1 hi
    exact blk6_adm _ _ _ _ a i h

lemma codeAt_blk6 (br cr : ℕ) (P : Program) (P' : Program) (off : ℕ)
    (hc : CodeAt P' off (rcode6 br cr P off)) (j : ℕ) (ins : Instr) (hj : P[j]? = some ins) :
    CodeAt P' (off + 6 * j) (blk6 br cr (tgt6 off P.length) (off + 6 * P.length) ins) := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hj
  set f := blk6 br cr (tgt6 off P.length) (off + 6 * P.length) with hf
  have hsplit : P = P.take j ++ (ins :: P.drop (j + 1)) := by
    rw [← he, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have h1 : rcode6 br cr P off = (P.take j).flatMap f ++ (f ins ++ (P.drop (j + 1)).flatMap f) := by
    unfold rcode6
    rw [← hf]
    conv_lhs => rw [hsplit]
    rw [← hsplit, ← List.flatMap_cons, ← List.flatMap_append, ← hsplit]
  rw [h1] at hc
  have h2 := hc.right.left
  have hl : ((P.take j).flatMap f).length = 6 * j := by
    rw [flatMap_len6 f (fun i => blk6_length _ _ _ _ i), List.length_take,
      Nat.min_eq_left hlt.le]
  rwa [hl] at h2

/-- Host cells outside the virtual region and the scratch cells are unchanged. -/
structure Fr6 (br cr : ℕ) (h h' : Mem) : Prop where
  R : ∀ a, a % 4 ≠ br → h'.R a = h.R a
  N : ∀ a, ¬ (900 ≤ a ∧ a < 904) → (∀ i, a ≠ 3 * i + cr) → h'.N a = h.N a

lemma Fr6.refl (br cr : ℕ) (h : Mem) : Fr6 br cr h h := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma Fr6.trans {br cr : ℕ} {a b c : Mem} (h1 : Fr6 br cr a b) (h2 : Fr6 br cr b c) :
    Fr6 br cr a c :=
  ⟨fun x hx => by rw [h2.R x hx, h1.R x hx],
    fun x a b => by rw [h2.N x a b, h1.N x a b]⟩

/-- The static destination of an instruction. -/
def sdst : Instr → ℕ
  | .rconst i _ => i
  | .radd i _ _ => i
  | .rsub i _ _ => i
  | .rmul i _ _ => i
  | .rdiv i _ _ => i
  | .rload i _ => i
  | .nconst i _ => i
  | .nadd i _ _ => i
  | .nsub i _ _ => i
  | .nload i _ => i
  | .rsqrt i _ => i
  | .gauss i => i
  | .unif i => i
  | _ => 0

def mxd (P : Program) : ℕ := (P.map sdst).foldr max 0

lemma sdst_le {P : Program} {ins : Instr} (h : ins ∈ P) : sdst ins ≤ mxd P := by
  unfold mxd
  induction P with
  | nil => simp at h
  | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.1 h with h | h
      · subst h; exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

/-- A MatMulTimeLP.step changes only cells below the static bound or at a stored address. -/
lemma step_local (P : Program) (ω : Tape) (t0 : ℕ) (v : State) (ins : Instr)
    (hi : P[v.pc]? = some ins) (c B : ℕ) (hs : sdst ins < c)
    (hr : ∀ i j, ins = Instr.rstore i j → v.N i < c)
    (hn : ∀ i j, ins = Instr.nstore i j → v.N i < c) :
    (MatMulTimeLP.step P ω t0 v).R c = v.R c ∧ (MatMulTimeLP.step P ω t0 v).N c = v.N c := by
  unfold MatMulTimeLP.step
  rw [hi]
  cases ins with
  | rstore i j =>
      have := hr i j rfl
      exact ⟨Function.update_of_ne (by omega) _ _, rfl⟩
  | nstore i j =>
      have := hn i j rfl
      exact ⟨rfl, Function.update_of_ne (by omega) _ _⟩
  | halt => exact ⟨rfl, rfl⟩
  | rblt i j l => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  | nblt i j l => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  | _ =>
      simp only [sdst] at hs
      first
        | exact ⟨Function.update_of_ne (by omega) _ _, rfl⟩
        | exact ⟨rfl, Function.update_of_ne (by omega) _ _⟩

lemma sim_step6 {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) (P P' : Program) (off : ℕ)
    (hc : CodeAt P' off (rcode6 br cr P off)) (ω : Tape) (t0 : ℕ) (v : State) (ins : Instr)
    (hi : P[v.pc]? = some ins) (ha : InstrAdmissible ins) (h1 : ins ≠ Instr.halt)
    (h : Mem) (hs : Sim br cr h v.R v.N) (z : h.N 0 = 0) (o : h.N 1 = 1) :
    ∃ (h' : Mem) (t k : ℕ),
      Run P' ⟨tgt6 off P.length v.pc, h.R, h.N⟩ t k
        ⟨tgt6 off P.length (MatMulTimeLP.step P ω t0 v).pc, h'.R, h'.N⟩ ∧
      Sim br cr h' (MatMulTimeLP.step P ω t0 v).R (MatMulTimeLP.step P ω t0 v).N ∧ Fr6 br cr h h' ∧
      h.N 902 ≤ h'.N 902 ∧
      (∀ i j, ins = Instr.rstore i j → v.N i ≤ h'.N 902) ∧
      (∀ i j, ins = Instr.nstore i j → v.N i ≤ h'.N 902) ∧
      (∀ (_ : DecidablePred (fun o => IsRealOp o)), k = if IsRealOp (some ins) then 1 else 0) := by
  classical
  have hlt : v.pc < P.length := (List.getElem?_eq_some_iff.1 hi).1
  have e0 : tgt6 off P.length v.pc = off + 6 * v.pc := by
    unfold tgt6; rw [Nat.min_eq_left hlt.le]
  have e1 : tgt6 off P.length (v.pc + 1) = off + 6 * v.pc + 1 + 5 := by
    unfold tgt6; rw [Nat.min_eq_left hlt]; omega
  have hb0 := codeAt_blk6 br cr P P' off hc v.pc ins hi
  unfold blk6 at hb0
  rw [e0]
  have e901 : ∀ k, 3 * k + cr ≠ 901 := fun k => by omega
  -- the tracking instruction
  set h1m := (extra cr ins).eff h with hh1
  have hfirst : Run P' ⟨off + 6 * v.pc, h.R, h.N⟩ 1 0 ⟨off + 6 * v.pc + 1, h1m.R, h1m.N⟩ := by
    have := run_op (P := P') (pc := off + 6 * v.pc) (extra cr ins) h hb0.head
    have c0 : (extra cr ins).cost = 0 := by cases ins <;> rfl
    rwa [c0] at this
  have hbody := hb0.tail
  have xR : h1m.R = h.R := by rw [hh1]; cases ins <;> rfl
  have xN : ∀ a, a ≠ 902 → a ≠ 903 → h1m.N a = h.N a := by
    intro a a2 a3
    rw [hh1]
    cases ins <;> exact Function.update_of_ne (by assumption) _ _
  have x902 : h.N 902 ≤ h1m.N 902 ∧
      (∀ i j, ins = Instr.rstore i j → v.N i ≤ h1m.N 902) ∧
      (∀ i j, ins = Instr.nstore i j → v.N i ≤ h1m.N 902) := by
    rw [hh1]
    refine ⟨?_, fun i j e => ?_, fun i j e => ?_⟩
    · cases ins <;> simp [extra, Op.eff, Function.update_apply]
    · subst e; simp [extra, Op.eff, hs.N]
    · subst e; simp [extra, Op.eff, hs.N]
  have hs1 : Sim br cr h1m v.R v.N :=
    ⟨fun i => by rw [xR]; exact hs.R i,
      fun i => by rw [xN _ (by omega) (by omega)]; exact hs.N i⟩
  have f1 : Fr6 br cr h h1m :=
    ⟨fun _ _ => by rw [xR], fun a x _ => xN a (by omega) (by omega)⟩
  -- the translated block
  suffices main : ∃ (h' : Mem) (t k : ℕ),
      Run P' ⟨off + 6 * v.pc + 1, h1m.R, h1m.N⟩ t k
        ⟨tgt6 off P.length (MatMulTimeLP.step P ω t0 v).pc, h'.R, h'.N⟩ ∧
      Sim br cr h' (MatMulTimeLP.step P ω t0 v).R (MatMulTimeLP.step P ω t0 v).N ∧ Fr6 br cr h1m h' ∧
      h'.N 902 = h1m.N 902 ∧
      (∀ (_ : DecidablePred (fun o => IsRealOp o)), k = if IsRealOp (some ins) then 1 else 0) by
    obtain ⟨h', t, k, r, s, f, e902, hk⟩ := main
    refine ⟨h', 1 + t, 0 + k, hfirst.trans r, s, f1.trans f, by rw [e902]; exact x902.1,
      fun i j e => by rw [e902]; exact x902.2.1 i j e,
      fun i j e => by rw [e902]; exact x902.2.2 i j e, fun d => by rw [Nat.zero_add]; exact hk d⟩
  have branch : ∀ (c : Cond) (l : ℕ) (b : Prop) [Decidable b],
      blk br cr (tgt6 off P.length) (off + 6 * P.length) ins
        = [c.instr (tgt6 off P.length l)] ++ (List.replicate 4 (Op.nconst 901 0)).map Op.toInstr →
      (c.holds h1m ↔ b) →
      MatMulTimeLP.step P ω t0 v = (if b then ⟨l, v.R, v.N⟩ else ⟨v.pc + 1, v.R, v.N⟩) →
      c.cost = (if IsRealOp (some ins) then 1 else 0) →
      ∃ (h' : Mem) (t k : ℕ),
        Run P' ⟨off + 6 * v.pc + 1, h1m.R, h1m.N⟩ t k
          ⟨tgt6 off P.length (MatMulTimeLP.step P ω t0 v).pc, h'.R, h'.N⟩ ∧
        Sim br cr h' (MatMulTimeLP.step P ω t0 v).R (MatMulTimeLP.step P ω t0 v).N ∧ Fr6 br cr h1m h' ∧
        h'.N 902 = h1m.N 902 ∧
        (∀ (_ : DecidablePred (fun o => IsRealOp o)), k = if IsRealOp (some ins) then 1 else 0) := by
    intro c l b _ hblk hcond hst hcost
    rw [hblk] at hbody
    rw [hst]
    have fin : ∀ k : ℕ, k = c.cost → ∀ (_ : DecidablePred (fun o => IsRealOp o)),
        k = if IsRealOp (some ins) then 1 else 0 := by
      intro k hk _
      rw [hk, hcost]; congr
    by_cases hbb : b
    · rw [if_pos hbb]
      have r := run_cond_true c h1m hbody.head (hcond.2 hbb)
      exact ⟨h1m, 1, c.cost, r, hs1, Fr6.refl _ _ _, rfl, fin _ rfl⟩
    · rw [if_neg hbb]
      have r := run_cond_false c h1m hbody.head (fun x => hbb (hcond.1 x))
      obtain ⟨m', r2, hR', hN'⟩ := run_nops (off + 6 * v.pc + 1 + 1) h1m hbody.tail
      have r3 := r.trans r2
      refine ⟨m', 1 + 4, c.cost + 0, ?_, ⟨fun i => by rw [hR']; exact hs1.R i,
        fun i => by rw [hN' _ (e901 i)]; exact hs1.N i⟩,
        ⟨fun a _ => by rw [hR'], fun a x _ => hN' a (by omega)⟩, hN' 902 (by decide),
        fin _ (Nat.add_zero _)⟩
      change Run P' _ _ _ ⟨tgt6 off P.length (v.pc + 1), m'.R, m'.N⟩
      rw [e1]
      exact r3
  by_cases hr : ∃ i j l, ins = Instr.rblt i j l
  · obtain ⟨i, j, l, e⟩ := hr
    refine branch (.rlt (4 * i + br) (4 * j + br)) l (v.R i < v.R j) (by rw [e]; rfl) ?_
      (by rw [e] at hi; simp [MatMulTimeLP.step, hi]) (by rw [e]; simp [Cond.cost, IsRealOp])
    simp [Cond.holds, hs1.R]
  by_cases hn : ∃ i j l, ins = Instr.nblt i j l
  · obtain ⟨i, j, l, e⟩ := hn
    refine branch (.nlt (3 * i + cr) (3 * j + cr)) l (v.N i < v.N j) (by rw [e]; rfl) ?_
      (by rw [e] at hi; simp [MatMulTimeLP.step, hi]) (by rw [e]; simp [Cond.cost, IsRealOp])
    simp [Cond.holds, hs1.N]
  have h2 : ∀ i j l, ins ≠ Instr.rblt i j l := fun i j l e => hr ⟨i, j, l, e⟩
  have h3 : ∀ i j l, ins ≠ Instr.nblt i j l := fun i j l e => hn ⟨i, j, l, e⟩
  obtain ⟨p1, p2, p3, p4⟩ := sim_ops hbr hcr P ω t0 v ins hi ha h1 h2 h3 h1m hs1
  have hblk : blk br cr (tgt6 off P.length) (off + 6 * P.length) ins
      = (pad (trOps br cr ins)).map Op.toInstr := by
    cases ins
    case halt => exact absurd rfl h1
    case rblt i j l => exact absurd rfl (h2 i j l)
    case nblt i j l => exact absurd rfl (h3 i j l)
    all_goals rfl
  rw [hblk] at hbody
  have r := run_ops _ _ h1m hbody
  rw [pad_length] at r
  refine ⟨effs (pad (trOps br cr ins)) h1m, 5, costs (pad (trOps br cr ins)), ?_, p2,
    ⟨p3.R, fun a x y => p3.N a (by omega) (by omega) y⟩,
    p3.N 902 (by decide) (by decide) (fun i => by omega), p4⟩
  rw [p1, e1]
  exact r

theorem sim_run6 {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) {P : Program} (hP : Admissible P)
    (P' : Program) (off : ℕ) (hc : CodeAt P' off (rcode6 br cr P off)) {v s : State} {t r : ℕ}
    (hrun : Run P v t r s) (h : Mem) (hs : Sim br cr h v.R v.N) (z : h.N 0 = 0) (o : h.N 1 = 1) :
    ∃ (h' : Mem) (t' : ℕ),
      Run P' ⟨tgt6 off P.length v.pc, h.R, h.N⟩ t' r ⟨tgt6 off P.length s.pc, h'.R, h'.N⟩ ∧
      Sim br cr h' s.R s.N ∧ Fr6 br cr h h' ∧ h.N 902 ≤ h'.N 902 ∧
      ∀ c, mxd P + h'.N 902 < c → s.R c = v.R c ∧ s.N c = v.N c := by
  classical
  induction hrun with
  | refl => exact ⟨h, 0, Run.refl _, hs, Fr6.refl _ _ _, le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | @snoc s1 s2 t r c _ hh hst hcost ih =>
      obtain ⟨h1, t1, r1, hs1, f1, le1, loc1⟩ := ih
      have z1 : h1.N 0 = 0 := by
        rw [f1.N 0 (by omega) (fun i => by omega), z]
      have o1 : h1.N 1 = 1 := by
        rw [f1.N 1 (by omega) (fun i => by omega), o]
      rcases hi : P[s1.pc]? with _ | ins
      · exact absurd (Or.inl hi) hh
      have hnh : ins ≠ Instr.halt := fun e => hh (Or.inr (by rw [hi, e]))
      have mem : ins ∈ P := List.mem_of_getElem? hi
      obtain ⟨h2, t2, k2, r2, hs2, f2, le2, xr, xn, hk⟩ := sim_step6 hbr hcr P P' off hc
        (fun _ => (0, 0)) 0 s1 ins hi (hP ins mem) hnh h1 hs1 z1 o1
      have loc2 : ∀ c, mxd P + h2.N 902 < c → s2.R c = v.R c ∧ s2.N c = v.N c := by
        intro c hc'
        have a := loc1 c (by omega)
        have b := step_local P (fun _ => (0, 0)) 0 s1 ins hi c 0
          (lt_of_le_of_lt (sdst_le mem) (by omega))
          (fun i j e => lt_of_le_of_lt (xr i j e) (by omega))
          (fun i j e => lt_of_le_of_lt (xn i j e) (by omega))
        rw [hst] at b
        exact ⟨b.1.trans a.1, b.2.trans a.2⟩
      rw [hst] at r2 hs2
      have ec : c = k2 := by
        rw [hcost (Classical.decPred _), hk (Classical.decPred _), hi]
      subst ec
      exact ⟨h2, _, r1.trans r2, hs2, f1.trans f2, le1.trans le2, loc2⟩

/-- Tracked relocation of a program which halts on `input`. -/
theorem FH_call {br cr : ℕ} (hbr : br < 4) (hcr : 1000 ≤ cr) {P : Program}
    (hP : Admissible P) {input : List ℝ} {ω : Tape} {t r : ℕ} (hh : HaltsAt P input ω t)
    (hr : realOps P input ω t ≤ r) (h : Mem)
    (hR : ∀ i, h.R (4 * i + br) = input.getD i 0) (hN : ∀ i, h.N (3 * i + cr) = 0)
    (z : h.N 0 = 0) (o : h.N 1 = 1) :
    FH (reloc6 br cr P) h (fun h' => (∀ i, h'.R (4 * i + br) = (stateAt P input ω t).R i) ∧
      (∀ c, mxd P + h'.N 902 + input.length < c →
        h'.R (4 * c + br) = 0 ∧ h'.N (3 * c + cr) = 0) ∧
      Fr6 br cr h h') r := by
  have run := run_of_halts hP hh
  have run' : Run P ⟨0, fun i => input.getD i 0, fun _ => 0⟩ t (realOps P input ω t)
      (stateAt P input ω t) := run
  intro P' off hc
  have hc' : CodeAt P' off (rcode6 br cr P off) := hc
  obtain ⟨h', t', r1, hs1, f1, _, loc⟩ := sim_run6 hbr hcr hP P' off hc' run' h ⟨hR, hN⟩ z o
  have e0 : tgt6 off P.length 0 = off := by simp [tgt6]
  rw [e0] at r1
  have q : (∀ i, h'.R (4 * i + br) = (stateAt P input ω t).R i) ∧
      (∀ c, mxd P + h'.N 902 + input.length < c →
        h'.R (4 * c + br) = 0 ∧ h'.N (3 * c + cr) = 0) ∧ Fr6 br cr h h' := by
    refine ⟨hs1.R, fun c hc => ?_, f1⟩
    obtain ⟨a, b⟩ := loc c (by omega)
    rw [hs1.R, hs1.N, a, b]
    exact ⟨List.getD_eq_default _ _ (by omega), rfl⟩
  rcases hh.1 with hnone | hhalt
  · have hge : P.length ≤ (stateAt P input ω t).pc := List.getElem?_eq_none_iff.1 hnone
    have e : tgt6 off P.length (stateAt P input ω t).pc = off + (reloc6 br cr P).size := by
      unfold tgt6 reloc6; rw [Nat.min_eq_right hge]
    rw [e] at r1
    exact ⟨h', _, _, r1, hr, q⟩
  · have hlt : (stateAt P input ω t).pc < P.length := (List.getElem?_eq_some_iff.1 hhalt).1
    have e : tgt6 off P.length (stateAt P input ω t).pc
        = off + 6 * (stateAt P input ω t).pc := by
      unfold tgt6; rw [Nat.min_eq_left hlt.le]
    rw [e] at r1
    have hb0 := codeAt_blk6 br cr P P' off hc' _ _ hhalt
    unfold blk6 at hb0
    set h1m := (extra cr Instr.halt).eff h' with hh1
    have hfirst := run_op (P := P') (extra cr Instr.halt) h' hb0.head
    have hb := hb0.tail
    have xR : h1m.R = h'.R := rfl
    have xN : ∀ a, a ≠ 903 → h1m.N a = h'.N a := fun a ha => Function.update_of_ne ha _ _
    have z1 : h1m.N 0 = 0 := by
      rw [xN 0 (by decide), f1.N 0 (by omega) (fun i => by omega), z]
    have o1 : h1m.N 1 = 1 := by
      rw [xN 1 (by decide), f1.N 1 (by omega) (fun i => by omega), o]
    have r2 := run_jump h1m hb.head (by rw [z1, o1]; exact Nat.one_pos)
    have r3 := (r1.trans hfirst).trans r2
    have c0 : (extra cr Instr.halt).cost = 0 := rfl
    rw [c0, Nat.add_zero, Nat.add_zero] at r3
    refine ⟨h1m, _, _, r3, hr, fun i => q.1 i, fun c hc => ?_, ⟨q.2.2.R, fun a x y => ?_⟩⟩
    · rw [xN 902 (by decide)] at hc
      rw [xR, xN _ (by omega)]
      exact q.2.1 c hc
    · rw [xN a (by omega)]
      exact q.2.2.N a x y

end VecBalPoly.Dev.P23
end

section
set_option autoImplicit false

namespace VecBalPoly.Dev.P23

open Finset VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P VecBalPoly.Dev.L21 Matrix
  VecBalPoly.Dev.Reloc MatMulTimeLP

variable {m n : ℕ}

/-! ### The mathematics of the loop -/

def Reach (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (st : St m n) : Prop :=
  ∃ sts hs, IsPrefixRun A k sts hs ∧ sts k = st

lemma reach_zero (A : Matrix (Fin m) (Fin n) ℝ) : Reach A 0 (cleanup A true (initState A)) :=
  ⟨fun _ => cleanup A true (initState A), fun _ _ => 0,
    ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩, rfl⟩

lemma reach_succ {A : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} {st : St m n} {h : Fin n → ℝ}
    (r : Reach A k st) (hK : K < (st.V.card : ℝ)) (hg : GoodDir A st h) :
    Reach A (k + 1) (VecBalPoly.step A st h) := by
  obtain ⟨sts, hs, ⟨h0, hr⟩, e⟩ := r
  refine ⟨Function.update sts (k + 1) (VecBalPoly.step A st h), Function.update hs k h,
    ⟨?_, fun j hj => ?_⟩, Function.update_self ..⟩
  · rw [Function.update_of_ne (by omega)]; exact h0
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | c
    · rw [Function.update_of_ne (by omega : j ≠ k + 1), Function.update_of_ne (by omega : j ≠ k),
        Function.update_of_ne (by omega : j + 1 ≠ k + 1)]
      exact hr j c
    · subst c
      rw [Function.update_of_ne (by omega : j ≠ j + 1), Function.update_self,
        Function.update_self, e]
      exact ⟨hK, hg, rfl⟩

lemma reach_facts : ∃ B : ℝ, 0 ≤ B ∧ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    (∀ j, ∑ i, A i j ^ 2 ≤ 1) → K < (n : ℝ) → ∀ k st, Reach A k st →
      (k : ℝ) ≤ B * (n : ℝ) ^ 7 ∧ IsClean A st ∧ L A st ≤ 2 ∧
        ∀ i σ, IsMedium A st i → u A st i σ ≤ 0 := by
  obtain ⟨C, hC⟩ := VecBalPoly.proposition_5_1
  refine ⟨max C 0, le_max_right _ _, fun m n A hA hK k st r => ?_⟩
  obtain ⟨sts, hs, hr, e⟩ := r
  obtain ⟨a, b, _⟩ := hC m n A hA hK k sts hs hr
  obtain ⟨_, b2, b3⟩ := a k le_rfl
  have cl := (Dev.Inv.run_clean hA hr k le_rfl).isClean hA
  rw [e] at cl b2 b3
  exact ⟨b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), cl, b3.le, b2⟩

/-! ### The input list -/

lemma length_layout (A : Matrix (Fin m) (Fin n) ℝ) : (layout m n A).length = m * n + 2 := by
  simp [layout, length_matToList]

lemma layout_state (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : ℕ) (hi : i < m * n + 2) :
    (layout m n A).getD i 0 = (stateLayout A st).getD i 0 := by
  have : stateLayout A st = layout m n A ++ (vecToList st.x ++
      vecToList (fun j => if j ∈ st.V then (1 : ℝ) else 0) ++
      matToList (fun i j => if j ∈ st.T i then (1 : ℝ) else 0) ++ vecToList st.c ++
      vecToList st.r) := by
    unfold stateLayout; simp only [List.append_assoc]
  rw [this, List.getD_append _ _ _ _ (by rw [length_layout]; exact hi)]

lemma layout_big (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) (hi : m * n + 2 ≤ i) :
    (layout m n A).getD i 0 = 0 :=
  List.getD_eq_default _ _ (by rw [length_layout]; exact hi)

lemma layout_m (A : Matrix (Fin m) (Fin n) ℝ) : (layout m n A).getD 0 0 = m := by simp [layout]

lemma layout_n (A : Matrix (Fin m) (Fin n) ℝ) : (layout m n A).getD 1 0 = n := by simp [layout]

lemma layout_A (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (layout m n A).getD (2 + (i * n + j)) 0 = A i j := by
  have h : i.val * n + j.val < m * n := cellLt i.isLt j.isLt
  rw [layout_state A (initState A) _ (by omega)]
  rw [(getD_state A (initState A) 0).2.1 _ (by unfold ell; omega)]
  exact in_A A _ _ i j

lemma ell_ge (m n : ℕ) : m * n + 2 ≤ ell m n := by
  unfold ell; omega

structure Inp3' (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (R : ℕ → ℝ) : Prop where
  inp : Inp3 A st R
  r100 : R 100 = m
  r101 : R 101 = n

lemma state_list (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (R : ℕ → ℝ) (h : Inp3' A st R)
    (c : ℕ) (hc : c < ell m n) : R (100 + c) = (stateLayout A st).getD c 0 := by
  rw [(getD_state A st 0).2.1 c hc]
  have bx_e : bx m n = 102 + m * n := rfl
  have bV_e : bV m n = bx m n + n := rfl
  have bT_e : bT m n = bV m n + n := rfl
  have bc_e : bc m n = bT m n + m * n := rfl
  have br_e : br m n = bc m n + m := rfl
  have ell_e : ell m n = 2 + 2 * (m * n) + 2 * n + 2 * m := rfl
  have split : ∀ d, d < m * n → ∃ (i : Fin m) (j : Fin n), d = i.val * n + j.val := by
    intro d hd
    have n0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h, Nat.mul_zero] at hd; omega
      · exact h
    refine ⟨⟨d / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩, ⟨d % n, Nat.mod_lt _ n0⟩, ?_⟩
    simp only
    rw [Nat.mul_comm]; exact (Nat.div_add_mod d n).symm
  rcases (show c = 0 ∨ c = 1 ∨ (2 ≤ c ∧ c < 2 + m * n) ∨ (2 + m * n ≤ c ∧ c < 2 + m * n + n) ∨
      (2 + m * n + n ≤ c ∧ c < 2 + m * n + n + n) ∨
      (2 + m * n + n + n ≤ c ∧ c < 2 + m * n + n + n + m * n) ∨
      (2 + m * n + n + n + m * n ≤ c ∧ c < 2 + m * n + n + n + m * n + m) ∨
      (2 + m * n + n + n + m * n + m ≤ c ∧ c < 2 + m * n + n + n + m * n + m + m) by omega)
    with h0 | h1 | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · subst h0; rw [in_m]; exact h.r100
  · subst h1; rw [in_n]; exact h.r101
  · obtain ⟨i, j, e⟩ := split (c - 2) (by omega)
    obtain rfl : c = 2 + (i.val * n + j.val) := by omega
    rw [in_A, ← h.inp.a i j]
    congr 1; omega
  · obtain ⟨j, hj⟩ : ∃ j : Fin n, c = 2 + m * n + j.val := ⟨⟨c - (2 + m * n), by omega⟩, by
      simp only; omega⟩
    subst hj
    rw [in_x, ← h.inp.x j]
    congr 1; omega
  · obtain ⟨j, hj⟩ : ∃ j : Fin n, c = 2 + m * n + n + j.val :=
      ⟨⟨c - (2 + m * n + n), by omega⟩, by simp only; omega⟩
    subst hj
    rw [in_V]
    have := h.inp.V j
    unfold vind at this
    rw [← this]
    congr 1; omega
  · obtain ⟨i, j, e⟩ := split (c - (2 + m * n + n + n)) (by omega)
    obtain rfl : c = 2 + m * n + n + n + (i.val * n + j.val) := by omega
    rw [in_T, ← h.inp.T i j]
    congr 1; omega
  · obtain ⟨i, hi⟩ : ∃ i : Fin m, c = 2 + m * n + n + n + m * n + i.val :=
      ⟨⟨c - (2 + m * n + n + n + m * n), by omega⟩, by simp only; omega⟩
    subst hi
    rw [in_c, ← h.inp.c i]
    congr 1; omega
  · obtain ⟨i, hi⟩ : ∃ i : Fin m, c = 2 + m * n + n + n + m * n + m + i.val :=
      ⟨⟨c - (2 + m * n + n + n + m * n + m), by omega⟩, by simp only; omega⟩
    subst hi
    rw [in_r, ← h.inp.r i]
    congr 1; omega

lemma Inp3'.congr {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} {R R' : ℕ → ℝ}
    (h : Inp3' A st R) (e : ∀ a, 100 ≤ a → a < bg m n → R' a = R a) : Inp3' A st R' := by
  have bx_e : bx m n = 102 + m * n := rfl
  have bV_e : bV m n = bx m n + n := rfl
  have bT_e : bT m n = bV m n + n := rfl
  have bc_e : bc m n = bT m n + m * n := rfl
  have br_e : br m n = bc m n + m := rfl
  have bg_e : bg m n = br m n + m + 1 := rfl
  refine ⟨⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩,
    by rw [e _ (by omega) (by omega)]; exact h.r100,
    by rw [e _ (by omega) (by omega)]; exact h.r101⟩
  · have : i.val * n + j.val < m * n := cellLt i.isLt j.isLt
    rw [e _ (by omega) (by omega)]; exact h.inp.a i j
  · have := j.isLt
    rw [e _ (by omega) (by omega)]; exact h.inp.x j
  · have := j.isLt
    rw [e _ (by omega) (by omega)]; exact h.inp.V j
  · have : i.val * n + j.val < m * n := cellLt i.isLt j.isLt
    rw [e _ (by omega) (by omega)]; exact h.inp.T i j
  · have := i.isLt
    rw [e _ (by omega) (by omega)]; exact h.inp.c i
  · have := i.isLt
    rw [e _ (by omega) (by omega)]; exact h.inp.r i

/-! ### The programs for the algorithm's own memory -/

def S0 : Stmt := .seq decode (.seq idxS (.seq initS (.seq (cleanupS true) countS)))

def S1 : Stmt := .seq stepS (.seq (cleanupS false) countS)

/-- The facts about the algorithm's memory at the head of the loop. -/
structure Alg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v : Mem) : Prop where
  inp : Inp3' A st v.R
  base : Base2 m n v
  cnt : v.N 60 = st.V.card

lemma count_after (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v : Mem) (hi : Inp3' A st v.R)
    (hB : Base2 m n v) : H countS v (Alg A st) n := by
  refine (countS_spec st.V v hB (fun j => ?_)).mono (fun w ⟨c, F, N⟩ => ?_) le_rfl
  · rw [hi.inp.V j]
    unfold vind ind
    congr 1
  refine ⟨hi.congr (fun a a1 _ => F a (by unfold Reg; omega)),
    hB.congr N (fun a a1 a2 => F a (by unfold Reg; omega)), c⟩

def s1Cost (m n : ℕ) : ℕ := n * 12 + (5 + (6 + (1 + n * 3))) + (cleanCost m n + n)

lemma S1_spec (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Fin n → ℝ) (v : Mem)
    (hi : Inp3' A st v.R) (hB : Base2 m n v) (hh : ∀ j : Fin n, v.R (bg m n + j) = h j) :
    H S1 v (Alg A (VecBalPoly.step A st h)) (s1Cost m n) := by
  unfold S1 s1Cost
  refine H.seq (stepS_spec A st h v hB hi.inp hi.r101 hh) (fun w ⟨i1, b1, e100, e101, _⟩ => ?_)
  refine H.seq (cleanupS_spec false A (preState st h) w b1 i1) (fun x ⟨i2, b2, f100, f101, _⟩ => ?_)
  exact count_after A _ x ⟨i2, by rw [f100, e100]; exact hi.r100,
    by rw [f101, e101]; exact hi.r101⟩ b2

def s0Cost (m n : ℕ) : ℕ := 10 * (m + n) + 30 + (0 + (m * (n * 2) + (cleanCost m n + n)))

lemma S0_spec (A : Matrix (Fin m) (Fin n) ℝ) (hn : 1 ≤ n) (v : Mem) (h0 : v.R 0 = m)
    (h1 : v.R 1 = n) (h100 : v.R 100 = m) (h101 : v.R 101 = n)
    (hA : ∀ (i : Fin m) (j : Fin n), v.R (102 + i * n + j) = A i j) :
    H S0 v (Alg A (cleanup A true (initState A))) (s0Cost m n) := by
  unfold S0 s0Cost
  refine H.seq (decode_spec m n hn v h0 h1) (fun w ⟨n0, n1, n2, n3, F⟩ => ?_)
  refine H.seq (idxS_spec m n w n0 n1 n2 n3) (fun x ⟨I, eR⟩ => ?_)
  have xR : ∀ a, 100 ≤ a → x.R a = v.R a := fun a ha => by
    rw [eR, F a (by omega) (by omega)]
  refine H.seq (initS_spec A x I (fun i j => by rw [xR _ (by omega)]; exact hA i j))
    (fun y ⟨i1, b1, e100, e101⟩ => ?_)
  refine H.seq (cleanupS_spec true A (initState A) y b1 i1) (fun z ⟨i2, b2, f100, f101, _⟩ => ?_)
  exact count_after A _ z ⟨i2, by rw [f100, e100, xR _ le_rfl]; exact h100,
    by rw [f101, e101, xR _ (by omega)]; exact h101⟩ b2

/-! ### Host routines -/

/-- Copy the state list from the algorithm's memory to the black box's input. -/
def ops1 : List Op :=
  [.nadd 31 30 30, .nadd 31 31 31, .nconst 32 403, .nadd 32 31 32, .nadd 33 31 1]

/-- Copy the black box's direction to the algorithm's memory. -/
def ops2 : List Op :=
  [.nadd 31 6 30, .nadd 31 31 31, .nadd 31 31 31, .nadd 32 31 1, .nconst 33 407, .nadd 33 31 33]

/-- Copy the signs to the output. -/
def ops3 : List Op :=
  [.nadd 31 6 30, .nadd 31 31 31, .nadd 31 31 31, .nconst 32 407, .nadd 32 31 32, .nadd 33 24 30]

lemma copy1_spec (h : Mem) (g0 : h.N 0 = 0) (g1 : h.N 1 = 1) (g6 : h.N 6 = ell m n) :
    H (copyL 6 ops1) h (fun h' => (∀ c < ell m n, h'.R (4 * c + 1) = h.R (4 * c + 403)) ∧
      (∀ a, a ≠ 0 → (∀ c < ell m n, a ≠ 4 * c + 1) → h'.R a = h.R a) ∧
      (∀ x < 30, h'.N x = h.N x) ∧ ∀ x, 900 ≤ x → h'.N x = h.N x) 0 := by
  have s := copy_spec 6 (ell m n) (by decide) ops1 (by decide)
    (fun k => 4 * k + 403) (fun k => 4 * k + 1) h g0 g1 g6
    (fun k hk m1 hN hc => by
      have a1 : m1.N 1 = 1 := by rw [hN 1 (by omega), g1]
      have ag : Agrees [(1, 1), (30, k)] m1.N := ((Agrees.nil _).cons hc).cons a1
      obtain ⟨hR, hv, hf⟩ := nev_spec ops1 _ _ m1 rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33]; omega, fun x hx => hf x (fun o ho => ?_)⟩
      simp only [ops1, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h <;> subst h <;> simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  exact (H_hi (by rfl) s).mono (fun h' ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩) le_rfl

lemma copy2_spec (h : Mem) (g0 : h.N 0 = 0) (g1 : h.N 1 = 1) (g3 : h.N 3 = n)
    (g6 : h.N 6 = ell m n) :
    H (copyL 3 ops2) h (fun h' =>
      (∀ k < n, h'.R (4 * (bg m n + k) + 3) = h.R (4 * (ell m n + k) + 1)) ∧
      (∀ a, a ≠ 0 → (∀ k < n, a ≠ 4 * (bg m n + k) + 3) → h'.R a = h.R a) ∧
      (∀ x < 30, h'.N x = h.N x) ∧ ∀ x, 900 ≤ x → h'.N x = h.N x) 0 := by
  have be := bg_eq m n
  have s := copy_spec 3 n (by decide) ops2 (by decide)
    (fun k => 4 * (ell m n + k) + 1) (fun k => 4 * (bg m n + k) + 3) h g0 g1 g3
    (fun k hk m1 hN hc => by
      have a1 : m1.N 1 = 1 := by rw [hN 1 (by omega), g1]
      have a6 : m1.N 6 = ell m n := by rw [hN 6 (by omega), g6]
      have ag : Agrees [(1, 1), (6, ell m n), (30, k)] m1.N :=
        (((Agrees.nil _).cons hc).cons a6).cons a1
      obtain ⟨hR, hv, hf⟩ := nev_spec ops2 _ _ m1 rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33]; omega, fun x hx => hf x (fun o ho => ?_)⟩
      simp only [ops2, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h <;> subst h <;> simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  exact (H_hi (by rfl) s).mono (fun h' ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩) le_rfl

/-- `N[24] := m n + 2`. -/
def offS : Stmt := .seq (block [.nconst 24 2]) (forN 23 2 (block [.nadd 24 24 3]))

lemma offS_spec (h : Mem) (g0 : h.N 0 = 0) (g1 : h.N 1 = 1) (g2 : h.N 2 = m) (g3 : h.N 3 = n) :
    H offS h (fun h' => h'.N 24 = m * n + 2 ∧ h'.R = h.R ∧
      ∀ x < 30, x ≠ 23 → x ≠ 24 → h'.N x = h.N x) 0 := by
  have t1 : H (block [.nconst 24 2]) h (fun h' => h'.N 24 = 2 ∧ h'.R = h.R ∧
      ∀ x, x ≠ 24 → h'.N x = h.N x) 0 := by
    refine (H.block (Q := fun h' => h'.N 24 = 2 ∧ h'.R = h.R ∧ ∀ x, x ≠ 24 → h'.N x = h.N x)
      ?_).mono (fun _ h => h) (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    exact ⟨Function.update_self .., trivial, fun x hx => Function.update_of_ne hx _ _⟩
  unfold offS
  refine (H.seq (r2 := 0) t1 (fun h1 ⟨a, b, c⟩ => ?_)).mono (fun _ h => h) le_rfl
  have main := H.for_ (c := 23) (bnd := 2) (K := m) (r := 0) (body := block [.nadd 24 24 3])
    (J := fun k y => y.N 24 = k * n + 2 ∧ y.R = h.R ∧ ∀ x < 30, x ≠ 23 → x ≠ 24 → y.N x = h.N x)
    (by decide) (by decide) h1 (by rw [c 0 (by decide), g0]) (by rw [c 1 (by decide), g1])
    (by rw [c 2 (by decide), g2])
    (fun k y v ⟨p, q, r⟩ => ⟨by
      simp only [Mem.setN]; rw [Function.update_of_ne (by decide)]; exact p, q, fun x hx hx3 hx' => by
      simp only [Mem.setN]; rw [Function.update_of_ne (by omega)]; exact r x hx hx3 hx'⟩)
    ⟨by rw [a]; omega, b, fun x _ _ hx => c x hx⟩
    (fun k hk y ⟨p, q, r⟩ hc hN => by
      have y3 : y.N 3 = n := by rw [r 3 (by decide) (by decide) (by decide), g3]
      refine (H.block (Q := fun w => (w.N 24 = (k + 1) * n + 2 ∧ w.R = h.R ∧
        ∀ x < 30, x ≠ 23 → x ≠ 24 → w.N x = h.N x) ∧ ∀ x ≤ 23, w.N x = y.N x) ?_).mono (fun _ h => h)
        (by simp [costs, Op.cost])
      simp only [effs, List.foldl, Op.eff]
      refine ⟨⟨?_, q, fun x hx hx3 hx' => ?_⟩, fun x hx => ?_⟩
      · rw [Function.update_self, p, y3]; ring
      · rw [Function.update_of_ne hx']; exact r x hx hx3 hx'
      · exact Function.update_of_ne (by omega) _ _)
  exact main.mono (fun w ⟨⟨p, q, r⟩, _⟩ => ⟨p, q, r⟩) (by simp)

/-- Zero the black box's memory. -/
def zeroInit (M : ℕ) : Stmt :=
  block [.nconst 20 M, .nadd 20 20 902, .nadd 20 20 6, .nadd 20 20 1]

def zeroBody : Stmt :=
  block [.nadd 31 30 30, .nadd 31 31 31, .nadd 31 31 1, .rstore 31 2, .nadd 32 30 30,
    .nadd 32 32 30, .nconst 33 1000, .nadd 32 32 33, .nstore 32 0]

def zeroS2 (M : ℕ) : Stmt := .seq (zeroInit M) (forN 30 20 zeroBody)

lemma zeroS2_spec (M : ℕ) (h : Mem) (g0 : h.N 0 = 0) (g1 : h.N 1 = 1) (g6 : h.N 6 = ell m n)
    (r2 : h.R 2 = 0) :
    H (zeroS2 M) h (fun h' =>
      (∀ c < M + h.N 902 + ell m n + 1, h'.R (4 * c + 1) = 0 ∧ h'.N (3 * c + 1000) = 0) ∧
      (∀ a, (∀ c < M + h.N 902 + ell m n + 1, a ≠ 4 * c + 1) → h'.R a = h.R a) ∧
      (∀ x, x ≠ 20 → x ≠ 30 → x ≠ 31 → x ≠ 32 → x ≠ 33 →
        (∀ c < M + h.N 902 + ell m n + 1, x ≠ 3 * c + 1000) → h'.N x = h.N x)) 0 := by
  set Z := M + h.N 902 + ell m n + 1 with hZ
  have t1 : H (zeroInit M) h (fun h' => h'.N 20 = Z ∧ h'.R = h.R ∧
      ∀ x, x ≠ 20 → h'.N x = h.N x) 0 := by
    refine (H.block (Q := fun h' => h'.N 20 = Z ∧ h'.R = h.R ∧ ∀ x, x ≠ 20 → h'.N x = h.N x)
      ?_).mono (fun _ h => h) (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, trivial, fun x hx => by simp only [Function.update_of_ne hx]⟩
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, g6, g1, hZ]
  unfold zeroS2
  refine (H.seq (r2 := 0) t1 (fun h1 ⟨a, b, c⟩ => ?_)).mono (fun _ h => h) le_rfl
  set J : ℕ → Mem → Prop := fun k y =>
    (∀ c < k, y.R (4 * c + 1) = 0 ∧ y.N (3 * c + 1000) = 0) ∧
    (∀ a, (∀ c < k, a ≠ 4 * c + 1) → y.R a = h.R a) ∧
    y.N 0 = 0 ∧
    (∀ x, x ≠ 20 → x ≠ 30 → x ≠ 31 → x ≠ 32 → x ≠ 33 →
      (∀ c < k, x ≠ 3 * c + 1000) → y.N x = h.N x) with hJ
  have main := H.for_ (c := 30) (bnd := 20) (K := Z) (r := 0) (body := zeroBody) (J := J)
    (by decide) (by decide) h1 (by rw [c 0 (by decide), g0]) (by rw [c 1 (by decide), g1]) a
    (fun k y v ⟨p, q, r, s⟩ => ⟨fun d hd => ⟨(p d hd).1, by
        simp only [Mem.setN]; rw [Function.update_of_ne (by omega)]; exact (p d hd).2⟩, q, by
        simp only [Mem.setN]; rw [Function.update_of_ne (by decide)]; exact r,
      fun x x1 x2 x3 x4 x5 x6 => by
        simp only [Mem.setN]; rw [Function.update_of_ne x2]; exact s x x1 x2 x3 x4 x5 x6⟩)
    ⟨fun d hd => absurd hd (Nat.not_lt_zero _), fun x _ => by rw [b],
      by rw [c 0 (by decide), g0], fun x x1 _ _ _ _ _ => c x x1⟩
    (fun k hk y ⟨p, q, r, s⟩ hc hN => by
      have y1 : y.N 1 = 1 := by rw [hN 1 (by decide), c 1 (by decide), g1]
      have y2 : y.R 2 = 0 := by rw [q 2 (fun d _ => by omega), r2]
      unfold zeroBody
      refine (H.block (Q := fun w => J (k + 1) w ∧ ∀ x ≤ 30, w.N x = y.N x) ?_).mono (fun _ h => h)
        (by simp [costs, Op.cost])
      have e1 : k + k + (k + k) + 1 = 4 * k + 1 := by omega
      have e3 : k + k + k + 1000 = 3 * k + 1000 := by omega
      have eR : (effs [.nadd 31 30 30, .nadd 31 31 31, .nadd 31 31 1, .rstore 31 2,
          .nadd 32 30 30, .nadd 32 32 30, .nconst 33 1000, .nadd 32 32 33, .nstore 32 0] y).R
          = Function.update y.R (4 * k + 1) 0 := by
        simp (disch := omega) only [effs, List.foldl, Op.eff, Function.update_self,
          Function.update_of_ne, hc, y1, y2, e1]
      have eN : ∀ x, x ≠ 31 → x ≠ 32 → x ≠ 33 → x ≠ 3 * k + 1000 →
          (effs [.nadd 31 30 30, .nadd 31 31 31, .nadd 31 31 1, .rstore 31 2,
          .nadd 32 30 30, .nadd 32 32 30, .nconst 33 1000, .nadd 32 32 33, .nstore 32 0] y).N x
          = y.N x := by
        intro x x1 x2 x3 x4
        simp (disch := omega) only [effs, List.foldl, Op.eff, Function.update_self,
          Function.update_of_ne, hc, e3]
      have eN' : (effs [.nadd 31 30 30, .nadd 31 31 31, .nadd 31 31 1, .rstore 31 2,
          .nadd 32 30 30, .nadd 32 32 30, .nconst 33 1000, .nadd 32 32 33, .nstore 32 0] y).N
          (3 * k + 1000) = 0 := by
        simp (disch := omega) only [effs, List.foldl, Op.eff, Function.update_self,
          Function.update_of_ne, hc, e3, r]
      refine ⟨⟨fun d hd => ?_, fun x hx => ?_, ?_, fun x x1 x2 x3 x4 x5 x6 => ?_⟩,
        fun x hx => eN x (by omega) (by omega) (by omega) (by omega)⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hd with c' | c'
        · refine ⟨?_, ?_⟩
          · rw [eR, Function.update_of_ne (by omega)]; exact (p d c').1
          · rw [eN _ (by omega) (by omega) (by omega) (by omega)]; exact (p d c').2
        · subst c'
          exact ⟨by rw [eR, Function.update_self], eN'⟩
      · rw [eR, Function.update_of_ne (hx k (Nat.lt_succ_self _))]
        exact q x (fun d hd => hx d (by omega))
      · rw [eN 0 (by decide) (by decide) (by decide) (by omega)]; exact r
      · rw [eN x x3 x4 x5 (x6 k (Nat.lt_succ_self _))]
        exact s x x1 x2 x3 x4 x5 (fun d hd => x6 d (by omega)))
  exact main.mono (fun w ⟨⟨p, q, _, s⟩, _⟩ => ⟨p, q, s⟩) (by simp)

/-! ### The branch `n ≤ K` -/

def onesBody : Stmt := block [.nadd 33 24 23, .rstore 33 0]

def onesS : Stmt := .seq offS (.seq (block [.rconst 0 1]) (forN 23 3 onesBody))

lemma onesS_spec (h : Mem) (g0 : h.N 0 = 0) (g1 : h.N 1 = 1) (g2 : h.N 2 = m) (g3 : h.N 3 = n)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    H onesS h (fun h' => (∀ j < n, h'.R (m * n + 2 + j) = 1) ∧
      ∀ x < 23, h'.N x = h.N x) 0 := by
  unfold onesS
  refine (H.seq (r2 := 0) (offS_spec h g0 g1 g2 g3) (fun a ⟨a24, _, aN⟩ => ?_)).mono
    (fun _ h => h) le_rfl
  have t2 : H (block [.rconst 0 1]) a (fun b => b.R 0 = 1 ∧ b.N = a.N) 0 := by
    refine (H.block (Q := fun b => b.R 0 = 1 ∧ b.N = a.N) ?_).mono (fun _ h => h)
      (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    exact ⟨by simp, trivial⟩
  refine (H.seq (r2 := 0) t2 (fun b ⟨b0, bN⟩ => ?_)).mono (fun _ h => h) le_rfl
  have bn : ∀ x < 23, b.N x = h.N x := fun x hx => by
    rw [bN]; exact aN x (by omega) (by omega) (by omega)
  have b24 : b.N 24 = m * n + 2 := by rw [bN]; exact a24
  have mn : 1 ≤ m * n := Nat.mul_pos hm hn
  set J : ℕ → Mem → Prop := fun k y => (∀ j < k, y.R (m * n + 2 + j) = 1) ∧ y.R 0 = 1 ∧
    y.N 24 = m * n + 2 ∧ ∀ x < 23, y.N x = h.N x with hJ
  have main := H.for_ (c := 23) (bnd := 3) (K := n) (r := 0) (body := onesBody) (J := J)
    (by decide) (by decide) b (by rw [bn 0 (by decide), g0]) (by rw [bn 1 (by decide), g1])
    (by rw [bn 3 (by decide), g3])
    (fun k y v ⟨p, q, r, t⟩ => ⟨p, q, by
      simp only [Mem.setN]; rw [Function.update_of_ne (by decide)]; exact r, fun x hx => by
      simp only [Mem.setN]; rw [Function.update_of_ne (by omega)]; exact t x hx⟩)
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), b0, b24, bn⟩
    (fun k hk y ⟨p, q, r, t⟩ hc hN => by
      unfold onesBody
      refine (H.block (Q := fun w => J (k + 1) w ∧ ∀ x ≤ 23, w.N x = y.N x) ?_).mono (fun _ h => h)
        (by simp [costs, Op.cost])
      have eR : (effs [.nadd 33 24 23, .rstore 33 0] y).R
          = Function.update y.R (m * n + 2 + k) 1 := by
        simp (disch := omega) only [effs, List.foldl, Op.eff, Function.update_self,
          Function.update_of_ne, hc, r, q]
      have eN : ∀ x, x ≠ 33 → (effs [.nadd 33 24 23, .rstore 33 0] y).N x = y.N x := by
        intro x hx
        simp only [effs, List.foldl, Op.eff]
        exact Function.update_of_ne hx _ _
      refine ⟨⟨fun j hj => ?_, ?_, by rw [eN 24 (by decide)]; exact r,
        fun x hx => by rw [eN x (by omega)]; exact t x hx⟩, fun x hx => eN x (by omega)⟩
      · rw [eR]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | c
        · rw [Function.update_of_ne (by omega)]; exact p j c
        · subst c; rw [Function.update_self]
      · rw [eR, Function.update_of_ne (by omega)]; exact q)
  exact main.mono (fun w ⟨⟨p, _, _, t⟩, _⟩ => ⟨p, t⟩) (by simp)

/-! ### Preparation -/

def prepR : Stmt :=
  .seq lenS (.seq copyS (.seq mS (.seq nS (block [.nconst 21 16]))))

structure Ready (A : Matrix (Fin m) (Fin n) ℝ) (h : Mem) : Prop where
  hn : HN m n h.N
  n21 : h.N 21 = 16
  r2 : h.R 2 = 0
  r3 : h.R 3 = m
  r7 : h.R 7 = n
  z1 : ∀ c, ell m n ≤ c → h.R (4 * c + 1) = 0
  z2 : ∀ x, 900 ≤ x → h.N x = 0
  l100 : h.R 403 = m
  l101 : h.R 407 = n
  lc : ∀ c, 2 ≤ c → c < ell m n → h.R (4 * c + 403) = (layout m n A).getD c 0

lemma prepR_spec (A : Matrix (Fin m) (Fin n) ℝ) (hm : 1 ≤ m) (hn : 17 ≤ n) (h : Mem)
    (z : h.N 0 = 0) (o : h.N 1 = 1) (a2 : h.N 2 = m) (a3 : h.N 3 = n)
    (hR : ∀ a, a ≠ 0 → a ≠ 1 → h.R a = (layout m n A).getD a 0)
    (hN : ∀ x, 900 ≤ x → h.N x = 0) : H prepR h (Ready A) (m + n + 4) := by
  have mn : n ≤ m * n := Nat.le_mul_of_pos_left n hm
  have hL : 2 ≤ ell m n := by unfold ell; omega
  have ellb : m * n + 2 ≤ ell m n := ell_ge m n
  have big : ∀ a, ell m n ≤ a → (layout m n A).getD a 0 = 0 := fun a ha =>
    layout_big A a (by omega)
  unfold prepR
  have s2 := lenS_spec (m := m) (n := n) h z o a2 a3
  refine (H.seq (r2 := 0 + (m + (n + 0))) s2 (fun m2 ⟨hn2, e7, e8, R2, N900⟩ => ?_)).mono
    (fun _ h => h) (by omega)
  have s3 := H_hi (S := copyS) (by rfl) (copyS_spec (ell m n) hL m2 hn2.i0 hn2.i1 e7 e8)
  refine H.seq s3 (fun m3 ⟨⟨c3, F3, N3⟩, h3⟩ => ?_)
  have hn3 : HN m n m3.N := hn2.congr (fun x hx => N3 x (by omega))
  have s4 := H_hi (S := mS) (by rfl) (mS_spec (m := m) m3 hn3.i0 hn3.i1 hn3.i2)
  refine H.seq s4 (fun m4 ⟨⟨d4, d8, d1, d3, d403, d2, F4, N4⟩, h4⟩ => ?_)
  have hn4 : HN m n m4.N := hn3.congr (fun x hx => N4 x (by omega))
  have s5 := H_hi (S := nS) (by rfl) (nS_spec (n := n) m4 hn4.i0 hn4.i1 hn4.i3 d4 d8)
  refine H.seq s5 (fun m5 ⟨⟨e8', e5, e7', e407, e6, F5, N5⟩, h5⟩ => ?_)
  have hn5 : HN m n m5.N := hn4.congr (fun x hx => N5 x (by omega))
  refine (H.block (Q := Ready A) ?_).mono (fun _ h => h) (by simp [costs, Op.cost])
  have R20 : ∀ a, a ≠ 0 → a ≠ 1 → m2.R a = (layout m n A).getD a 0 := fun a x y => by
    rw [R2]; exact hR a x y
  have late : ∀ a, a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 8 → a ≠ 12 →
      a ≠ 0 → a ≠ 403 → a ≠ 407 → m5.R a = m3.R a := by
    intro a p1 p2 p3 p4 p5 p6 p7 p8 p12 p0 p403 p407
    rw [F5 a p5 p6 p7 p8 p12 p407, F4 a p0 p1 p2 p3 p4 p8 p403]
  have eN : ∀ x, x ≠ 21 → (effs [.nconst 21 16] m5).N x = m5.N x := by
    intro x hx
    simp only [effs, List.foldl, Op.eff]
    exact Function.update_of_ne hx _ _
  have eR : (effs [.nconst 21 16] m5).R = m5.R := rfl
  refine ⟨hn5.congr (fun x hx => eN x (by omega)), by simp [effs, Op.eff], ?_, ?_, ?_,
    fun c hc => ?_, fun x hx => ?_, ?_, ?_, fun c c2 cl => ?_⟩
  · rw [eR, F5 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), d2]
  · rw [eR, F5 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), d3]
  · rw [eR, e7']
  · have ec : 72 ≤ ell m n := by unfold ell; omega
    rw [eR, late _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega),
      F3 _ (by omega) (fun i' _ h' => by unfold Dst; omega), R20 _ (by omega) (by omega)]
    exact big _ (by omega)
  · rw [eN x (by omega), h5 x hx, h4 x hx, h3 x hx, N900 x hx]; exact hN x hx
  · rw [eR, F5 403 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), d403]
  · rw [eR, e407]
  · rw [eR, late _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega), (c3 c c2 cl).2.2,
      R20 c (by omega) (by omega)]

/-! ### The loop -/

def vm (h : Mem) : Mem := ⟨fun i => h.R (4 * i + 3), fun i => h.N (3 * i + 1002)⟩

structure LInv (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (h : Mem) : Prop where
  hn : HN m n h.N
  n21 : h.N 21 = 16
  r2 : h.R 2 = 0
  z1 : ∀ c, ell m n ≤ c → h.R (4 * c + 1) = 0
  z2 : ∀ c, h.N (3 * c + 1000) = 0
  v : ∃ st, Reach A k st ∧ Alg A st (vm h)

noncomputable def body (P1 : Program) : Frag :=
  (Frag.ofStmt (copyL 6 ops1)).seq ((reloc6 1 1000 P1).seq ((Frag.ofStmt (copyL 3 ops2)).seq
    ((Frag.ofStmt (zeroS2 (mxd P1))).seq (reloc 3 1002 (RAM.prog S1)))))

/-- What the black box delivers. -/
def CallOK (P1 : Program) (r : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Prop :=
  ∃ t : ℕ, HaltsAt P1 (stateLayout A st) (fun _ => (0, 0)) t ∧
    realOps P1 (stateLayout A st) (fun _ => (0, 0)) t ≤ r ∧
    GoodDir A st (outputAt P1 (stateLayout A st) (fun _ => (0, 0)) t n)

lemma body_spec {P1 : Program} (hP1 : VecBalPoly.Admissible P1) {r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (h : Mem) (hI : LInv A k h)
    (hcall : ∀ st, Reach A k st → (16 < st.V.card) → CallOK P1 r A st)
    (hc : h.N 21 < h.N 1182) :
    FH (body P1) h (LInv A (k + 1)) (r + s1Cost m n) := by
  obtain ⟨hn, n21, r2, z1, z2, st, hreach, halg⟩ := hI
  have card : 16 < st.V.card := by
    have e : h.N 1182 = st.V.card := halg.cnt
    rw [n21, e] at hc; exact hc
  have KV : K < (st.V.card : ℝ) := by
    rw [Dev.Inv.K_eq]; exact_mod_cast card
  obtain ⟨t, ht, hr, hg⟩ := hcall st hreach card
  set out := outputAt P1 (stateLayout A st) (fun _ => (0, 0)) t n with hout
  have be := bg_eq m n
  have ellb := ell_ge m n
  obtain ⟨l0, _, gB, _, _⟩ := getD_state A st 0
  unfold body
  have f1 := FH_ofH (copy1_spec (m := m) (n := n) h hn.i0 hn.i1 hn.i6)
  refine (FH.seq (r2 := r + (0 + (0 + s1Cost m n))) f1 (fun h1 ⟨c1, F1, N1, G1⟩ => ?_)).mono
    (fun _ h => h) (by omega)
  have hn1 : HN m n h1.N := hn.congr (fun x hx => N1 x (by omega))
  have V1 : ∀ c, h1.R (4 * c + 1) = (stateLayout A st).getD c 0 := by
    intro c
    rcases Nat.lt_or_ge c (ell m n) with q | q
    · rw [c1 c q, show 4 * c + 403 = 4 * (100 + c) + 3 by omega]
      exact state_list A st (vm h).R halg.inp c q
    · rw [F1 _ (by omega) (fun d hd => by omega), z1 c q, gB c q]
  have Z1 : ∀ i, h1.N (3 * i + 1000) = 0 := fun i => by rw [G1 _ (by omega)]; exact z2 i
  have f2 := FH_call (br := 1) (cr := 1000) (by decide) (by decide) hP1 ht hr h1 V1 Z1 hn1.i0
    hn1.i1
  refine FH.seq f2 (fun h2 ⟨c2, cz, F2⟩ => ?_)
  have hn2 : HN m n h2.N := hn1.congr (fun x hx => F2.N x (by omega) (fun i => by omega))
  have f3 := FH_ofH (copy2_spec (m := m) (n := n) h2 hn2.i0 hn2.i1 hn2.i3 hn2.i6)
  refine FH.seq f3 (fun h3 ⟨c3, F3, N3, G3⟩ => ?_)
  have hn3 : HN m n h3.N := hn2.congr (fun x hx => N3 x (by omega))
  have r23 : h3.R 2 = 0 := by
    rw [F3 2 (by omega) (fun j _ => by omega), F2.R 2 (by omega), F1 2 (by omega)
      (fun c _ => by omega), r2]
  have f4 := FH_ofH (zeroS2_spec (m := m) (n := n) (mxd P1) h3 hn3.i0 hn3.i1 hn3.i6 r23)
  refine FH.seq f4 (fun h4 ⟨c4, F4, N4⟩ => ?_)
  have hn4 : HN m n h4.N := hn3.congr (fun x hx => N4 x (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun c _ => by omega))
  have e902 : h3.N 902 = h2.N 902 := G3 902 (by omega)
  have len : (stateLayout A st).length = ell m n := l0
  -- the black box's memory is zero again
  have allz : ∀ c, h4.R (4 * c + 1) = 0 ∧ h4.N (3 * c + 1000) = 0 := by
    intro c
    rcases Nat.lt_or_ge c (mxd P1 + h3.N 902 + ell m n + 1) with q | q
    · exact c4 c q
    have big : mxd P1 + h2.N 902 + (stateLayout A st).length < c := by rw [len]; omega
    obtain ⟨u, w⟩ := cz c big
    refine ⟨?_, ?_⟩
    · rw [F4 _ (fun d hd => by omega), F3 _ (by omega) (fun j _ => by omega)]; exact u
    · rw [N4 _ (by omega) (by omega) (by omega) (by omega) (by omega) (fun d hd => by omega),
        G3 _ (by omega)]
      exact w
  -- the algorithm's memory
  have vR : ∀ a, (∀ j < n, a ≠ bg m n + j) → h4.R (4 * a + 3) = h.R (4 * a + 3) := by
    intro a ha
    rw [F4 _ (fun d _ => by omega), F3 _ (by omega) (fun j hj e => ha j hj (by omega)),
      F2.R _ (by omega), F1 _ (by omega) (fun c _ => by omega)]
  have vN : ∀ x < 100, h4.N (3 * x + 1002) = h.N (3 * x + 1002) := by
    intro x hx
    rw [N4 _ (by omega) (by omega) (by omega) (by omega) (by omega) (fun d _ => by omega),
      G3 _ (by omega), F2.N _ (by omega) (fun i => by omega), G1 _ (by omega)]
  have vg : ∀ j : Fin n, (vm h4).R (bg m n + j) = out j := by
    intro j
    show h4.R (4 * (bg m n + j) + 3) = _
    rw [F4 _ (fun d _ => by omega), c3 j j.isLt, c2]
    rw [hout]
    unfold outputAt
    rw [len]
  have inp4 : Inp3' A st (vm h4).R :=
    halg.inp.congr (fun a _ a2 => vR a (fun j _ => by omega))
  have base4 : Base2 m n (vm h4) := by
    have bs := bases m n
    refine halg.base.congr (fun x hx => vN x (by omega)) (fun a a1 a2 => ?_)
    exact vR a (fun j _ => by omega)
  have s := S1_spec A st out (vm h4) inp4 base4 vg
  have f5 := FH_sub (br := 3) (cr := 1002) (by decide) (by decide) s h4
    ⟨fun _ => rfl, fun _ => rfl⟩ hn4.i0 hn4.i1
  refine f5.mono (fun h5 ⟨v5, alg5, sim, F5⟩ => ?_) le_rfl
  have keepN : ∀ x < 900, h5.N x = h4.N x := fun x hx =>
    F5.N x (by omega) (by omega) (fun i => by omega)
  have e5 : vm h5 = v5 := by
    obtain ⟨sr, sn⟩ := sim
    unfold vm
    cases v5
    simp only [Mem.mk.injEq]
    exact ⟨funext sr, funext sn⟩
  refine ⟨hn4.congr (fun x hx => keepN x (by omega)), ?_, ?_, fun c _ => ?_, fun c => ?_,
    VecBalPoly.step A st out, reach_succ hreach KV hg, by rw [e5]; exact alg5⟩
  · rw [keepN 21 (by decide), N4 21 (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun c _ => by omega), N3 21 (by decide), F2.N 21 (by omega) (fun i => by omega),
      N1 21 (by decide), n21]
  · rw [F5.R 2 (by omega), F4 2 (fun d _ => by omega), r23]
  · rw [F5.R _ (by omega)]; exact (allz c).1
  · rw [F5.N _ (by omega) (by omega) (fun i => by omega)]; exact (allz c).2

end VecBalPoly.Dev.P23

namespace VecBalPoly.Dev.P23

open Finset VecBalPoly VecBalPoly.Dev.RAM VecBalPoly.Dev.D1P VecBalPoly.Dev.L21 Matrix
  VecBalPoly.Dev.Reloc MatMulTimeLP

variable {m n : ℕ}

/-! ### The whole program -/

def outS : Stmt := .seq offS (copyL 3 ops3)

lemma outS_spec (h : Mem) (g0 : h.N 0 = 0) (g1 : h.N 1 = 1) (g2 : h.N 2 = m) (g3 : h.N 3 = n)
    (g6 : h.N 6 = ell m n) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    H outS h (fun h' => (∀ k < n, h'.R (m * n + 2 + k) = h.R (4 * (bg m n + k) + 3)) ∧
      h'.N 0 < h'.N 1) 0 := by
  have be := bg_eq m n
  have mn : 1 ≤ m * n := Nat.mul_pos hm hn
  have e : m * n + 2 + n ≤ ell m n := by unfold ell; omega
  unfold outS
  refine (H.seq (r2 := 0) (offS_spec h g0 g1 g2 g3) (fun a ⟨a24, aR, aN⟩ => ?_)).mono
    (fun _ h => h) le_rfl
  have a0 : a.N 0 = 0 := by rw [aN 0 (by decide) (by decide) (by decide), g0]
  have a1' : a.N 1 = 1 := by rw [aN 1 (by decide) (by decide) (by decide), g1]
  have a3 : a.N 3 = n := by rw [aN 3 (by decide) (by decide) (by decide), g3]
  have a6 : a.N 6 = ell m n := by rw [aN 6 (by decide) (by decide) (by decide), g6]
  have s := copy_spec 3 n (by decide) ops3 (by decide)
    (fun k => 4 * (bg m n + k) + 3) (fun k => m * n + 2 + k) a a0 a1' a3
    (fun k hk m1 hN hc => by
      have b1 : m1.N 1 = 1 := by rw [hN 1 (by omega), a1']
      have b6 : m1.N 6 = ell m n := by rw [hN 6 (by omega), a6]
      have b24 : m1.N 24 = m * n + 2 := by rw [hN 24 (by omega), a24]
      have ag : Agrees [(1, 1), (6, ell m n), (24, m * n + 2), (30, k)] m1.N :=
        ((((Agrees.nil _).cons hc).cons b24).cons b6).cons b1
      obtain ⟨hR, hv, hf⟩ := nev_spec ops3 _ _ m1 rfl ag
      have v32 := hv 32 _ rfl
      have v33 := hv 33 _ rfl
      refine ⟨hR, by rw [v32]; omega, by rw [v33], fun x hx => hf x (fun o ho => ?_)⟩
      simp only [ops3, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h <;> subst h <;> simp only [dstN] <;> omega)
    (fun i _ j _ e => by omega) (fun k _ => by omega) (fun k _ i _ => by omega)
  exact s.mono (fun b ⟨p, _, q⟩ => ⟨fun k hk => by rw [p k hk, aR], by
    rw [q 0 (by decide), q 1 (by decide), a0, a1']; exact Nat.one_pos⟩) le_rfl

noncomputable def big (P1 : Program) : Frag :=
  (Frag.ofStmt prepR).seq ((reloc 3 1002 (RAM.prog S0)).seq
    ((floop (.nlt 21 1182) (body P1)).seq
      ((reloc 3 1002 (RAM.prog roundS)).seq (Frag.ofStmt outS))))

noncomputable def mainF (P1 : Program) : Frag :=
  (Frag.ofStmt decode).seq ((Frag.ofStmt (block [.nconst 21 16, .nconst 22 17])).seq
    ((Frag.guard 3 22 (Frag.ofStmt onesS)).seq (Frag.guard 21 3 (big P1))))

def bigCost (m n M rc : ℕ) : ℕ :=
  m + n + 4 + (s0Cost m n + (M * (rc + s1Cost m n) + n * 1))

lemma big_spec {P1 : Program} (hP1 : VecBalPoly.Admissible P1) (A : Matrix (Fin m) (Fin n) ℝ)
    (hm : 1 ≤ m) (hn : 17 ≤ n) (M rc : ℕ)
    (hk : ∀ k st, Reach A k st → k < M)
    (hcall : ∀ k st, Reach A k st → 16 < st.V.card → CallOK P1 rc A st)
    (h : Mem) (z : h.N 0 = 0) (o : h.N 1 = 1) (a2 : h.N 2 = m) (a3 : h.N 3 = n)
    (hR : ∀ a, a ≠ 0 → a ≠ 1 → h.R a = (layout m n A).getD a 0)
    (hN : ∀ x, 900 ≤ x → h.N x = 0) :
    FH (big P1) h (fun h' => Alg22Output A (fun j => h'.R (m * n + 2 + j)) ∧ h'.N 0 < h'.N 1)
      (bigCost m n M rc) := by
  have be := bg_eq m n
  have ellb := ell_ge m n
  unfold big bigCost
  refine FH.seq (FH_ofH (prepR_spec A hm hn h z o a2 a3 hR hN)) (fun h1 hr => ?_)
  have v100 : (vm h1).R 100 = m := hr.l100
  have v101 : (vm h1).R 101 = n := hr.l101
  have vA : ∀ (i : Fin m) (j : Fin n), (vm h1).R (102 + i * n + j) = A i j := by
    intro i j
    have : i.val * n + j.val < m * n := cellLt i.isLt j.isLt
    show h1.R (4 * (102 + i * n + j) + 3) = _
    rw [show 4 * (102 + i.val * n + j.val) + 3 = 4 * (2 + (i * n + j)) + 403 by omega,
      hr.lc _ (by omega) (by omega)]
    exact layout_A A i j
  have s0 := S0_spec A (by omega) (vm h1) hr.r3 hr.r7 v100 v101 vA
  have f0 := FH_sub (br := 3) (cr := 1002) (by decide) (by decide) s0 h1
    ⟨fun _ => rfl, fun _ => rfl⟩ hr.hn.i0 hr.hn.i1
  refine FH.seq f0 (fun h2 ⟨v2, alg2, sim2, F2⟩ => ?_)
  have vm_eq : ∀ (x : Mem) (v : Mem), Sim 3 1002 x v.R v.N → vm x = v := by
    intro x v ⟨sr, sn⟩
    unfold vm
    cases v
    simp only [Mem.mk.injEq]
    exact ⟨funext sr, funext sn⟩
  have I0 : LInv A 0 h2 := by
    have keepN : ∀ x < 900, h2.N x = h1.N x := fun x hx =>
      F2.N x (by omega) (by omega) (fun i => by omega)
    refine ⟨hr.hn.congr (fun x hx => keepN x (by omega)), by rw [keepN 21 (by decide)]; exact hr.n21,
      by rw [F2.R 2 (by omega)]; exact hr.r2, fun c hc => by
        rw [F2.R _ (by omega)]; exact hr.z1 c hc, fun c => by
        rw [F2.N _ (by omega) (by omega) (fun i => by omega)]; exact hr.z2 _ (by omega),
      _, reach_zero A, by rw [vm_eq h2 v2 sim2]; exact alg2⟩
  have loop := FH_loop (c := .nlt 21 1182) (F := body P1) (LInv A) M (rc + s1Cost m n)
    (fun k y hy => by rw [hy.hn.i0, hy.hn.i1]; exact Nat.one_pos)
    (fun k y hy hc => by
      obtain ⟨st, hreach, _⟩ := hy.v
      exact ⟨hk k st hreach, body_spec hP1 A k y hy (hcall k) hc⟩) h2 I0
  refine FH.seq (r1 := M * (rc + s1Cost m n)) (loop.mono (fun _ h => h) (by simp [Cond.cost]))
    (fun h3 ⟨k, I, hex⟩ => ?_)
  obtain ⟨hn3, n21, _, _, _, st, hreach, alg3⟩ := I
  have card : st.V.card ≤ 16 := by
    have e : h3.N 1182 = st.V.card := alg3.cnt
    have x : ¬ h3.N 21 < h3.N 1182 := hex
    rw [n21, e] at x; omega
  have s2 := roundS_spec st.x (vm h3) alg3.base alg3.inp.inp.x
  have f2 := FH_sub (br := 3) (cr := 1002) (by decide) (by decide) s2 h3
    ⟨fun _ => rfl, fun _ => rfl⟩ hn3.i0 hn3.i1
  refine (FH.seq (r2 := 0) f2 (fun h4 ⟨v4, ⟨p, _⟩, sim4, F4⟩ => ?_)).mono (fun _ h => h) (by omega)
  have keepN : ∀ x < 900, h4.N x = h3.N x := fun x hx =>
    F4.N x (by omega) (by omega) (fun i => by omega)
  have hn4 : HN m n h4.N := hn3.congr (fun x hx => keepN x (by omega))
  have s3 := outS_spec (m := m) (n := n) h4 hn4.i0 hn4.i1 hn4.i2 hn4.i3 hn4.i6 hm (by omega)
  obtain ⟨h5, t, kk, he, hkk, hq⟩ := H_hi (S := outS) (by rfl) s3
  have out : ∀ j : Fin n, h5.R (m * n + 2 + j) = roundSigns st j := by
    intro j
    rw [hq.1.1 j j.isLt, sim4.R, p j]
    rfl
  have jmp : h5.N 0 < h5.N 1 := hq.1.2
  refine (FH.ofExec he hkk ⟨?_, jmp⟩)
  obtain ⟨sts, hs, hrun, e⟩ := hreach
  refine Or.inr ⟨?_, k, sts, hs, ⟨hrun, ?_⟩, ?_⟩
  · rw [Dev.Inv.K_eq]; exact_mod_cast (show 16 < n by omega)
  · rw [e, Dev.Inv.K_eq]; exact_mod_cast card
  · rw [e]; exact funext out

lemma main_spec {P1 : Program} (hP1 : VecBalPoly.Admissible P1) (A : Matrix (Fin m) (Fin n) ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (M rc : ℕ)
    (hk : 17 ≤ n → ∀ k st, Reach A k st → k < M)
    (hcall : 17 ≤ n → ∀ k st, Reach A k st → 16 < st.V.card → CallOK P1 rc A st) :
    FH (mainF P1) ⟨fun i => (layout m n A).getD i 0, fun _ => 0⟩
      (fun h' => Alg22Output A (fun j => h'.R (m * n + 2 + j)))
      (10 * (m + n) + 30 + (if 17 ≤ n then bigCost m n M rc else 0)) := by
  set m00 : Mem := ⟨fun i => (layout m n A).getD i 0, fun _ => 0⟩ with hm00
  unfold mainF
  have d := H_hi (S := decode) (by rfl) (decode_spec m n hn m00 (layout_m A) (layout_n A))
  refine (FH.seq (r2 := 0 + (0 + (if 17 ≤ n then bigCost m n M rc else 0))) (FH_ofH d)
    (fun h1 ⟨⟨z1, o1, a2, a3, F⟩, G⟩ => ?_)).mono (fun _ h => h) (by omega)
  have cb : H (block [.nconst 21 16, .nconst 22 17]) h1 (fun h2 => h2.R = h1.R ∧ h2.N 21 = 16 ∧
      h2.N 22 = 17 ∧ ∀ x, x ≠ 21 → x ≠ 22 → h2.N x = h1.N x) 0 := by
    refine (H.block (Q := fun h2 => h2.R = h1.R ∧ h2.N 21 = 16 ∧ h2.N 22 = 17 ∧
      ∀ x, x ≠ 21 → x ≠ 22 → h2.N x = h1.N x) ?_).mono (fun _ h => h) (by simp [costs, Op.cost])
    simp only [effs, List.foldl, Op.eff]
    refine ⟨trivial, ?_, Function.update_self .., fun x x1 x2 => ?_⟩
    · rw [Function.update_of_ne (by decide), Function.update_self]
    · rw [Function.update_of_ne x2, Function.update_of_ne x1]
  refine FH.seq (FH_ofH cb) (fun h2 ⟨eR, n21, n22, N⟩ => ?_)
  have z2 : h2.N 0 = 0 := by rw [N 0 (by decide) (by decide), z1]
  have o2 : h2.N 1 = 1 := by rw [N 1 (by decide) (by decide), o1]
  have b2 : h2.N 2 = m := by rw [N 2 (by decide) (by decide), a2]
  have b3 : h2.N 3 = n := by rw [N 3 (by decide) (by decide), a3]
  have R2 : ∀ a, a ≠ 0 → a ≠ 1 → h2.R a = (layout m n A).getD a 0 := fun a x y => by
    rw [eR, F a x y]
  have N2 : ∀ x, 900 ≤ x → h2.N x = 0 := fun x hx => by
    rw [N x (by omega) (by omega), G x hx]
  have j2 : h2.N 0 < h2.N 1 := by rw [z2, o2]; exact Nat.one_pos
  rcases Nat.lt_or_ge n 17 with small | large
  · have ones := onesS_spec (m := m) (n := n) h2 z2 o2 b2 b3 hm hn
    refine (FH.seq (r1 := 0) (r2 := 0)
      (M := fun h3 => (∀ j < n, h3.R (m * n + 2 + j) = 1) ∧ ∀ x < 23, h3.N x = h2.N x)
      (FH.guard (fun _ => FH_ofH ones) (fun c => absurd (by rw [b3, n22]; exact small) c))
      (fun h3 ⟨p, q⟩ => ?_)).mono (fun _ h => h) (by rw [if_neg (by omega)])
    refine FH.guard (fun c => ?_) (fun _ => ⟨?_, ?_⟩)
    · rw [q 21 (by decide), q 3 (by decide), n21, b3] at c
      omega
    · refine Or.inl ⟨?_, ?_⟩
      · rw [Dev.Inv.K_eq]; exact_mod_cast (show n ≤ 16 by omega)
      · funext j; exact p j j.isLt
    · rw [q 0 (by decide), q 1 (by decide)]; exact j2
  · have b := big_spec hP1 A hm large M rc (hk large) (hcall large) h2 z2 o2 b2 b3 R2 N2
    refine (FH.seq (r1 := 0) (r2 := bigCost m n M rc) (M := fun h3 => h3 = h2)
      (FH.guard (fun c => ?_) (fun _ => ⟨rfl, j2⟩))
      (fun h3 e => ?_)).mono (fun _ h => h) (by rw [if_pos large])
    · rw [b3, n22] at c; omega
    · rw [e]
      refine FH.guard (fun _ => b.mono (fun _ h => h.1) le_rfl) (fun c => absurd ?_ c)
      rw [n21, b3]; omega

/-! ### Arithmetic -/

lemma cleanCost_le (m n : ℕ) (hn : 1 ≤ n) : cleanCost m n ≤ 40 * (m * n ^ 2) + 3 * n := by
  have h2 : n ≤ n ^ 2 := by nlinarith
  have r : rowCost n ≤ 40 * n ^ 2 := by
    unfold rowCost
    have e : n * 3 + (1 + (n * 5 + (n * (n * 11 + 1) + (n * 11 + 8))))
        = 11 * n ^ 2 + 20 * n + 9 := by ring
    rw [e]; omega
  unfold cleanCost
  have := Nat.mul_le_mul_left m r
  have e : m * (40 * n ^ 2) = 40 * (m * n ^ 2) := by ring
  omega

lemma s1Cost_le (m n : ℕ) (hn : 17 ≤ n) : s1Cost m n ≤ 40 * (m * n ^ 2 + n ^ 3 + m) := by
  have c := cleanCost_le m n (by omega)
  have h3 : 17 * n ≤ n ^ 3 := by
    have : 17 ≤ n ^ 2 := by nlinarith
    calc 17 * n ≤ n ^ 2 * n := Nat.mul_le_mul_right _ this
      _ = n ^ 3 := by ring
  unfold s1Cost
  omega

lemma total_le (m n : ℕ) (hm : 1 ≤ m) (hn : 17 ≤ n) (M rc : ℕ) (B C21 Lg : ℝ) (hB : 0 ≤ B)
    (hC : 0 ≤ C21) (hL : 1 ≤ Lg) (hM : (M : ℝ) ≤ B * (n : ℝ) ^ 7 + 1)
    (hrc : (rc : ℝ) ≤ C21 * ((m : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) ^ 3 + m) * Lg) :
    ((10 * (m + n) + 30 + bigCost m n M rc : ℕ) : ℝ)
      ≤ (2 * (B + 1) * (C21 + 40) + 400) * ((m : ℝ) * (n : ℝ) ^ 9 + (n : ℝ) ^ 10) * Lg := by
  set X : ℕ := m * n ^ 2 + n ^ 3 + m with hX
  set Y : ℕ := m * n ^ 9 + n ^ 10 with hY
  have n1 : 1 ≤ n := by omega
  have mY : m ≤ Y := le_trans (Nat.le_mul_of_pos_right m (Nat.pow_pos n1)) (Nat.le_add_right _ _)
  have nY : n ≤ Y := le_trans (Nat.le_self_pow (by omega) n) (Nat.le_add_left _ _)
  have mnY : m * n ^ 2 ≤ Y :=
    le_trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_right n1 (by omega))) (Nat.le_add_right _ _)
  have mn1 : m * n ≤ m * n ^ 2 := Nat.mul_le_mul_left m (Nat.le_self_pow (by omega) n)
  have c := cleanCost_le m n n1
  have s1 := s1Cost_le m n hn
  -- everything outside the loop
  have pre : 10 * (m + n) + 30 + (m + n + 4 + (s0Cost m n + n * 1)) ≤ 300 * Y := by
    unfold s0Cost
    have e : m * (n * 2) = 2 * (m * n) := by ring
    omega
  have n7X : n ^ 7 * X ≤ 2 * Y := by
    have e : n ^ 7 * X = m * n ^ 9 + n ^ 10 + m * n ^ 7 := by rw [hX]; ring
    have : m * n ^ 7 ≤ m * n ^ 9 := Nat.mul_le_mul_left m (Nat.pow_le_pow_right n1 (by omega))
    rw [e, hY]; omega
  have XL : (0 : ℝ) ≤ (X : ℝ) * Lg := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have eX : ((m : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) ^ 3 + m) = (X : ℝ) := by rw [hX]; push_cast; ring
  have eY : ((m : ℝ) * (n : ℝ) ^ 9 + (n : ℝ) ^ 10) = (Y : ℝ) := by rw [hY]; push_cast; ring
  rw [eX] at hrc
  rw [eY]
  have s1' : (s1Cost m n : ℝ) ≤ 40 * (X : ℝ) * Lg := by
    have a : (s1Cost m n : ℝ) ≤ 40 * (X : ℝ) := by exact_mod_cast s1
    have : (40 * (X : ℝ)) * 1 ≤ (40 * (X : ℝ)) * Lg :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    linarith
  have it : (rc : ℝ) + (s1Cost m n : ℝ) ≤ (C21 + 40) * ((X : ℝ) * Lg) := by nlinarith
  have loop : (M : ℝ) * ((rc : ℝ) + (s1Cost m n : ℝ))
      ≤ 2 * (B + 1) * (C21 + 40) * ((Y : ℝ) * Lg) := by
    have n7 : (1 : ℝ) ≤ (n : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast n1)
    have M' : (M : ℝ) ≤ (B + 1) * (n : ℝ) ^ 7 := by nlinarith
    have h := mul_le_mul M' it (by positivity) (mul_nonneg (by linarith) (by positivity))
    have q : (n : ℝ) ^ 7 * (X : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast n7X
    have q' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (by linarith : (0 : ℝ) ≤ Lg))
      (mul_nonneg (by linarith : (0 : ℝ) ≤ B + 1) (by linarith : (0 : ℝ) ≤ C21 + 40))
    calc _ ≤ (B + 1) * (n : ℝ) ^ 7 * ((C21 + 40) * ((X : ℝ) * Lg)) := h
      _ = (B + 1) * (C21 + 40) * ((n : ℝ) ^ 7 * (X : ℝ) * Lg) := by ring
      _ ≤ (B + 1) * (C21 + 40) * (2 * (Y : ℝ) * Lg) := q'
      _ = 2 * (B + 1) * (C21 + 40) * ((Y : ℝ) * Lg) := by ring
  have pre' : ((10 * (m + n) + 30 + (m + n + 4 + (s0Cost m n + n * 1)) : ℕ) : ℝ)
      ≤ 300 * ((Y : ℝ) * Lg) := by
    have a : ((10 * (m + n) + 30 + (m + n + 4 + (s0Cost m n + n * 1)) : ℕ) : ℝ) ≤ 300 * (Y : ℝ) := by
      exact_mod_cast pre
    have : (300 * (Y : ℝ)) * 1 ≤ (300 * (Y : ℝ)) * Lg :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    linarith
  have split : 10 * (m + n) + 30 + bigCost m n M rc
      = 10 * (m + n) + 30 + (m + n + 4 + (s0Cost m n + n * 1)) + M * (rc + s1Cost m n) := by
    unfold bigCost; omega
  have YL : (0 : ℝ) ≤ (Y : ℝ) * Lg := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have lc : ((M * (rc + s1Cost m n) : ℕ) : ℝ) = (M : ℝ) * ((rc : ℝ) + (s1Cost m n : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_add]
  rw [split, Nat.cast_add, lc]
  linarith only [pre', loop, YL]

end VecBalPoly.Dev.P23

theorem VecBalPoly.chk_proposition_2_3 :
    ∃ P : MatMulTimeLP.Program, Admissible P ∧ ∃ C : ℝ,
      ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, (∀ j, ∑ i, A i j ^ 2 ≤ 1) →
      ∀ ω : MatMulTimeLP.Tape, ∃ t : ℕ, MatMulTimeLP.HaltsAt P (layout m n A) ω t ∧
        (realOps P (layout m n A) ω t : ℝ) ≤
          C * ((m : ℝ) * (n : ℝ) ^ 9 + (n : ℝ) ^ 10) * Real.log (2 + m + n) ∧
        Alg22Output A (MatMulTimeLP.outputAt P (layout m n A) ω t n) := by
  obtain ⟨P1, hP1, C21, hC, h21⟩ := VecBalPoly.Dev.P23.call21
  obtain ⟨B, hB, facts⟩ := VecBalPoly.Dev.P23.reach_facts
  refine ⟨(VecBalPoly.Dev.P23.mainF P1).prog, VecBalPoly.Dev.Reloc.Frag.prog_admissible _,
    2 * (B + 1) * (C21 + 40) + 400, fun m n hm hn A hA ω => ?_⟩
  set Lg := Real.log (2 + m + n) with hLg
  have L1 : 1 ≤ Lg := by
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hLg, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℕ := ⌊B * (n : ℝ) ^ 7⌋₊ + 1 with hMdef
  set rc : ℕ := ⌊C21 * ((m : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) ^ 3 + m) * Lg⌋₊ with hrcdef
  have K16 : (VecBalPoly.K : ℝ) = 16 := rfl
  have nK : 17 ≤ n → VecBalPoly.K < (n : ℝ) := fun h => by
    rw [K16]; exact_mod_cast (show 16 < n by omega)
  have main := VecBalPoly.Dev.P23.main_spec hP1 A hm hn M rc
    (fun large k st r => by
      obtain ⟨a, _⟩ := facts m n A hA (nK large) k st r
      exact Nat.lt_succ_of_le (Nat.le_floor a))
    (fun large k st r card => by
      obtain ⟨_, cl, l2, med⟩ := facts m n A hA (nK large) k st r
      obtain ⟨t, ht, hr, hg⟩ := h21 m n A st hm cl
        (by rw [K16]; exact_mod_cast card) l2 med (fun _ => (0, 0))
      exact ⟨t, ht, Nat.le_floor hr, hg⟩)
  obtain ⟨t, h', ht, hr, eR, hQ⟩ := VecBalPoly.Dev.Reloc.FH.run_prog main ω
  refine ⟨t, ht, ?_, ?_⟩
  swap
  · have e : MatMulTimeLP.outputAt (VecBalPoly.Dev.P23.mainF P1).prog (layout m n A) ω t n
        = fun j : Fin n => h'.R (m * n + 2 + j) := by
      funext j
      unfold MatMulTimeLP.outputAt
      rw [eR, VecBalPoly.Dev.P23.length_layout]
    rw [e]; exact hQ
  have Y0 : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ 9 + (n : ℝ) ^ 10 := by positivity
  refine le_trans (Nat.cast_le.2 hr) ?_
  rcases Nat.lt_or_ge n 17 with small | large
  · rw [if_neg (by omega), Nat.add_zero]
    have m1 : m ≤ m * n ^ 9 := Nat.le_mul_of_pos_right m (Nat.pow_pos hn)
    have n1 : n ≤ n ^ 10 := Nat.le_self_pow (by omega) n
    have p1 : 1 ≤ n ^ 10 := Nat.pow_pos hn
    have a : 10 * (m + n) + 30 ≤ 40 * (m * n ^ 9 + n ^ 10) := by omega
    have a' : ((10 * (m + n) + 30 : ℕ) : ℝ) ≤ 40 * ((m : ℝ) * (n : ℝ) ^ 9 + (n : ℝ) ^ 10) := by
      exact_mod_cast a
    refine a'.trans ?_
    have c40 : (40 : ℝ) ≤ 2 * (B + 1) * (C21 + 40) + 400 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ B + 1) (by linarith : (0 : ℝ) ≤ C21 + 40)]
    calc 40 * ((m : ℝ) * (n : ℝ) ^ 9 + (n : ℝ) ^ 10)
        ≤ (2 * (B + 1) * (C21 + 40) + 400) * ((m : ℝ) * (n : ℝ) ^ 9 + (n : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_right c40 Y0
      _ = (2 * (B + 1) * (C21 + 40) + 400) * ((m : ℝ) * (n : ℝ) ^ 9 + (n : ℝ) ^ 10) * 1 :=
          (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left L1 (mul_nonneg (by linarith) Y0)
  · rw [if_pos large]
    refine VecBalPoly.Dev.P23.total_le m n hm large M rc B C21 Lg hB hC L1 ?_ ?_
    · rw [hMdef, Nat.cast_add, Nat.cast_one]
      have := Nat.floor_le (mul_nonneg hB (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 7))
      linarith
    · exact Nat.floor_le (mul_nonneg (mul_nonneg hC (by positivity)) (by linarith))
end

theorem solution : type_of% @VecBalPoly.chk_proposition_2_3 := @VecBalPoly.chk_proposition_2_3
