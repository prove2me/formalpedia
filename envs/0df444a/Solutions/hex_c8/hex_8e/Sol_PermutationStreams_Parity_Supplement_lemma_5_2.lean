-- Prove2me | solution 1 for PermutationStreams.Parity.Supplement.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:18:45.423985+00:00
-- url     : https://prove2.me/submissions/8dae2cf2-fd16-4af6-b50d-56bac153cc2b

import Definitions.hex_26.hex_a2.Def_PermutationStreams_Parity_Supplement_Patterns
import Definitions.hex_e7.hex_e8.Def_PermutationStreams_Parity_Supplement_Statistics

namespace PermStreamsL52

open PermutationStreams.Parity.Supplement PatternRangeCounting1593.RangeCounting

variable {n : ℕ} (π : Equiv.Perm (Fin n))

lemma prefMax_ge (i j : Fin n) (h : j ≤ i) : val π j ≤ prefMax π i := by
  unfold prefMax val
  have : (π j : ℕ) + 1 ≤ ((Finset.univ.filter (fun j : Fin n => j ≤ i)).image
      (fun j => (π j : ℕ) + 1)).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨j, by simp [h], rfl⟩)
  exact_mod_cast this

lemma prefMax_eq (i : Fin n) : ∃ k, k ≤ i ∧ prefMax π i = val π k := by
  unfold prefMax val
  have hne : ((Finset.univ.filter (fun j : Fin n => j ≤ i)).image
      (fun j => (π j : ℕ) + 1)).Nonempty := ⟨_, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩
  obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup _ hne id
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨k, by simpa using hk, ?_⟩
  rw [hxe]; push_cast; rfl

lemma sum_Ico_shift (a d : ℕ) :
    2 * ∑ v ∈ Finset.Ico (a + 1) (a + 1 + d), ((v : ℤ) - a) = (d : ℤ) * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), mul_add, ih]
    push_cast; ring

lemma T_eq (i : Fin n) :
    T (prefMax π i - val π i) = ∑ j : Fin n,
      if val π i < val π j ∧ val π j ≤ prefMax π i then val π j - val π i else 0 := by
  obtain ⟨k, hk, hM⟩ := prefMax_eq π i
  have hge := prefMax_ge π i i le_rfl
  rw [hM] at hge ⊢
  set m : ℕ := (π k : ℕ) + 1 with hm
  set a : ℕ := (π i : ℕ) with ha
  have hmn : m ≤ n := by have := (π k).isLt; omega
  have hvk : val π k = (m : ℤ) := by simp [val, hm]
  have hvi : val π i = (a : ℤ) + 1 := by simp [val, ha]
  rw [hvk] at hge ⊢
  have hsum : (∑ j : Fin n,
      if val π i < val π j ∧ val π j ≤ (m : ℤ) then val π j - val π i else 0)
      = ∑ v ∈ Finset.Ico (a + 1) m, ((v : ℤ) - a) := by
    rw [show (∑ j : Fin n,
      if val π i < val π j ∧ val π j ≤ (m : ℤ) then val π j - val π i else 0) =
      ∑ v : Fin n, (if a < (v : ℕ) ∧ (v : ℕ) + 1 ≤ m then ((v : ℕ) : ℤ) - a else 0) from ?_]
    · rw [Fin.sum_univ_eq_sum_range (fun v => if a < v ∧ v + 1 ≤ m then ((v : ℤ)) - a else 0),
        ← Finset.sum_filter]
      congr 1
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    · rw [← Equiv.sum_comp π (fun v : Fin n =>
        if a < (v : ℕ) ∧ (v : ℕ) + 1 ≤ m then ((v : ℕ) : ℤ) - a else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [val]
      split_ifs <;> omega
  rw [hsum]
  obtain ⟨d, hd⟩ : ∃ d, m = a + 1 + d := ⟨m - (a + 1), by omega⟩
  rw [hd, hvi]
  have h2 := sum_Ico_shift a d
  unfold T
  rw [show ((a + 1 + d : ℕ) : ℤ) - ((a : ℤ) + 1) = d by push_cast; ring]
  omega

lemma split (i j : Fin n) :
    (if val π i < val π j ∧ val π j ≤ prefMax π i then val π j - val π i else 0) =
      (if j < i ∧ π i < π j then val π j - val π i else 0) +
      (if i < j ∧ val π i < val π j ∧ val π j < prefMax π i then val π j - val π i else 0) := by
  obtain ⟨k, hk, hM⟩ := prefMax_eq π i
  have hlt : π i < π j ↔ val π i < val π j := by
    simp only [val, Fin.lt_def]; omega
  rcases lt_trichotomy j i with h | rfl | h
  · have := prefMax_ge π i j h.le
    have h' : ¬ i < j := not_lt.mpr h.le
    simp only [h, h', true_and, false_and, if_false, add_zero, hlt]
    split_ifs <;> first | rfl | omega
  · simp
  · have h' : ¬ j < i := not_lt.mpr h.le
    simp only [h, h', true_and, false_and, if_false, zero_add]
    have hne : val π j ≠ prefMax π i := by
      rw [hM]; intro he
      have : π j = π k := by
        simp only [val] at he; exact Fin.ext (by omega)
      have := π.injective this; subst this
      exact absurd (lt_of_lt_of_le h hk) (lt_irrefl _)
    split_ifs with h1 h2 h2 <;> first | rfl | omega

theorem main_eq :
    E312 π = ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun q => q.1 < q.2 ∧ val π q.1 < val π q.2 ∧ val π q.2 < prefMax π q.1),
        (val π q.2 - val π q.1) := by
  unfold E312 W
  simp_rw [T_eq, split, Finset.sum_add_distrib]
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm (f := fun i j => if j < i ∧ π i < π j then val π j - val π i else 0)]
  ring

lemma filter_nonempty_iff :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun q => q.1 < q.2 ∧ val π q.1 < val π q.2 ∧ val π q.2 < prefMax π q.1)).Nonempty ↔
      ∃ a i j : Fin n, a < i ∧ i < j ∧ π i < π j ∧ π j < π a := by
  constructor
  · rintro ⟨⟨i, j⟩, hq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨hij, h1, h2⟩ := hq
    obtain ⟨k, hk, hM⟩ := prefMax_eq π i
    rw [hM] at h2
    have hki : k ≠ i := by rintro rfl; omega
    refine ⟨k, i, j, lt_of_le_of_ne hk hki, hij, ?_, ?_⟩ <;>
      simp only [val, Fin.lt_def] at * <;> omega
  · rintro ⟨a, i, j, hai, hij, h1, h2⟩
    have := prefMax_ge π i a hai.le
    refine ⟨(i, j), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hij, ?_, ?_⟩ <;> simp only [val, Fin.lt_def] at * <;> omega

lemma contains_iff :
    Contains pat312 π ↔ ∃ a i j : Fin n, a < i ∧ i < j ∧ π i < π j ∧ π j < π a := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, f.lt_iff_lt.mpr (by decide), f.lt_iff_lt.mpr (by decide),
      (hf 1 2).mp (by decide), (hf 2 0).mp (by decide)⟩
  · rintro ⟨a, i, j, hai, hij, h1, h2⟩
    have hs : StrictMono (![a, i, j] : Fin 3 → Fin n) := by
      refine Fin.strictMono_iff_lt_succ.mpr fun t => ?_
      fin_cases t <;> simpa
    refine ⟨OrderEmbedding.ofStrictMono _ hs, fun x y => ?_⟩
    simp only [OrderEmbedding.coe_ofStrictMono]
    fin_cases x <;> fin_cases y <;> simp [pat312] <;> omega

end PermStreamsL52

open PermutationStreams.Parity.Supplement PatternRangeCounting1593.RangeCounting in
theorem solution (n : ℕ) (π : Equiv.Perm (Fin n)) :
    E312 π = ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun q => q.1 < q.2 ∧ val π q.1 < val π q.2 ∧ val π q.2 < prefMax π q.1),
        (val π q.2 - val π q.1) ∧
    0 ≤ E312 π ∧ (E312 π = 0 ↔ Avoids pat312 π) := by
  have hE := PermStreamsL52.main_eq π
  have hpos : ∀ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun q => q.1 < q.2 ∧ val π q.1 < val π q.2 ∧ val π q.2 < prefMax π q.1),
      0 < val π q.2 - val π q.1 := by
    intro q hq
    simp only [Finset.mem_filter] at hq
    linarith [hq.2.2.1]
  refine ⟨hE, hE ▸ Finset.sum_nonneg fun q hq => (hpos q hq).le, ?_⟩
  rw [hE, Finset.sum_eq_zero_iff_of_nonneg fun q hq => (hpos q hq).le, Avoids,
    PermStreamsL52.contains_iff, ← PermStreamsL52.filter_nonempty_iff]
  constructor
  · rintro h ⟨q, hq⟩
    exact absurd (h q hq) (hpos q hq).ne'
  · intro h q hq
    exact absurd ⟨q, hq⟩ h
