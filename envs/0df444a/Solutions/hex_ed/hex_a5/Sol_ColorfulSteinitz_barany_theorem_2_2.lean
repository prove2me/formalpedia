-- Prove2me | solution 1 for ColorfulSteinitz.barany_theorem_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:44:04.468346+00:00
-- url     : https://prove2.me/submissions/fa5052c4-952a-4ed1-a98e-6f5456b8e06f

import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace BAR22

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sum_pairs (g : ℕ → E) (m : ℕ) :
    ∑ i ∈ range m, (g (2*i) + g (2*i+1)) = ∑ i ∈ range (2*m), g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show 2*(m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ]
    abel

theorem sum_blocks (g : ℕ → E) (m k : ℕ) :
    ∑ t ∈ range (m*k), g t = ∑ i ∈ range m, ∑ j ∈ range k, g (i*k + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show (m+1)*k = m*k + k by ring, sum_range_add, ih, sum_range_succ]

theorem sum_perm_range (n : ℕ) (f : ℕ → ℕ) (hmap : ∀ q < n, f q < n)
    (hinj : ∀ q1 q2, q1 < n → q2 < n → f q1 = f q2 → q1 = q2) (g : ℕ → E) :
    ∑ q ∈ range n, g (f q) = ∑ i ∈ range n, g i := by
  classical
  have hinj' : Set.InjOn f (range n : Set ℕ) := by
    intro a ha b hb h
    exact hinj a b (mem_range.mp ha) (mem_range.mp hb) h
  have himg : (range n).image f = range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (hmap q (mem_range.mp hq))
    · rw [card_image_of_injOn hinj']
  rw [← sum_image (f := g) hinj', himg]

theorem sum_fin_filter (n m : ℕ) (hm : m ≤ n) (F : Fin n → E) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), F i =
      ∑ q ∈ range m, (if h : q < n then F ⟨q, h⟩ else 0) := by
  classical
  rw [sum_filter]
  have hr : range m = (range n).filter (fun q => q < m) := by
    ext q; simp only [mem_range, mem_filter]; omega
  rw [hr, sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun q => if q < m then (if h : q < n then F ⟨q, h⟩ else 0) else 0) n]
  refine sum_congr rfl (fun i _ => ?_)
  simp [i.2]


theorem transfer_step (k n : ℕ) (A : Fin k → ℕ → E) (L U V : ℝ)
    (hAL : ∀ j i, i < n → ‖A j i‖ ≤ L)
    (hsum : ∑ j, ∑ i ∈ range n, A j i = 0)
    (hU : ∀ m ≤ n, ‖∑ j, ∑ i ∈ range m, A j i‖ ≤ U)
    (hV : ∀ (p : ℕ) (b : Fin k → Fin p → E), (∀ j i, ‖b j i‖ ≤ L) →
      ∃ ε : Fin k → Fin p → ℝ, (∀ j i, ε j i = 1 ∨ ε j i = -1) ∧ ∀ m : ℕ, m ≤ p →
        ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin p => (i : ℕ) < m), ε j i • b j i‖ ≤ V) :
    ∃ f : Fin k → ℕ → ℕ, (∀ j q, q < n → f j q < n) ∧
      (∀ j q1 q2, q1 < n → q2 < n → f j q1 = f j q2 → q1 = q2) ∧
      ∀ m ≤ n, ‖∑ j, ∑ q ∈ range m, A j (f j q)‖ ≤ U / 2 + V := by
  classical
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (Nat.zero_le _))
  have hV0 : 0 ≤ V := by
    obtain ⟨ε, -, hε⟩ := hV 0 (fun _ i => i.elim0) (fun _ i => i.elim0)
    simpa using hε 0 le_rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ q => q, fun _ q h => h, fun _ _ _ _ _ h => h, fun m _ => ?_⟩
    simp only [Finset.univ_eq_empty, sum_empty, norm_zero]
    linarith
  set p := n / 2 with hp
  set B : Fin k → ℕ → E := fun j i => (1/2 : ℝ) • (A j (2*i) - A j (2*i+1)) with hB
  have hBL : ∀ j i, i < p → ‖B j i‖ ≤ L := by
    intro j i hi
    simp only [hB, norm_smul]
    have := norm_sub_le (A j (2*i)) (A j (2*i+1))
    have h1 := hAL j (2*i) (by omega); have h2 := hAL j (2*i+1) (by omega)
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  obtain ⟨ε, hε, hεV⟩ := hV p (fun j i => B j i) (fun j i => hBL j i i.2)
  set e : Fin k → ℕ → ℝ := fun j i => if h : i < p then ε j ⟨i, h⟩ else 1 with he
  have he1 : ∀ j i, e j i = 1 ∨ e j i = -1 := by
    intro j i
    simp only [he]
    split_ifs
    · exact hε _ _
    · exact Or.inl rfl
  have hsign : ∀ m ≤ p, ‖∑ j, ∑ i ∈ range m, e j i • B j i‖ ≤ V := by
    intro m hm
    have hrw : ∑ j, ∑ i ∈ range m, e j i • B j i =
        ∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin p => (i : ℕ) < m), ε j i • B j i := by
      refine sum_congr rfl (fun j _ => ?_)
      rw [sum_fin_filter p m hm (fun i : Fin p => ε j i • B j i)]
      refine sum_congr rfl (fun q hq => ?_)
      have hq' : q < p := lt_of_lt_of_le (mem_range.mp hq) hm
      simp only [he, dif_pos hq']
    rw [hrw]
    exact hεV m hm
  set c : Fin k → ℕ → ℕ := fun j i => if 0 < e j i then 0 else 1 with hc
  have hc1 : ∀ j i, c j i ≤ 1 := fun j i => by simp only [hc]; split_ifs <;> omega
  set f : Fin k → ℕ → ℕ := fun j q => if q < p then 2*q + c j q
    else if n - p ≤ q then 2*(n-1-q) + 1 - c j (n-1-q) else n - 1 with hf
  have hmap : ∀ j q, q < n → f j q < n := by
    intro j q hq
    have := hc1 j q; have := hc1 j (n-1-q)
    simp only [hf]
    split_ifs <;> omega
  have hinj : ∀ j q1 q2, q1 < n → q2 < n → f j q1 = f j q2 → q1 = q2 := by
    intro j q1 q2 h1 h2 heq
    have a1 := hc1 j q1; have a2 := hc1 j q2
    have a3 := hc1 j (n-1-q1); have a4 := hc1 j (n-1-q2)
    simp only [hf] at heq
    split_ifs at heq with g1 g2 g3 g4 g5 g6 g7 g8 <;> try omega
    · have hq : q1 = n - 1 - q2 := by omega
      have : c j q1 = c j (n-1-q2) := by rw [hq]
      omega
    · have hq : q2 = n - 1 - q1 := by omega
      have : c j q2 = c j (n-1-q1) := by rw [hq]
      omega
  -- per-term identities
  have hfront : ∀ j q, q < p →
      A j (f j q) = (1/2 : ℝ) • (A j (2*q) + A j (2*q+1)) + e j q • B j q := by
    intro j q hq
    have hfq : f j q = 2*q + c j q := by simp only [hf, if_pos hq]
    rw [hfq]
    rcases he1 j q with h | h
    · have : c j q = 0 := by simp [hc, h]
      rw [this, h, add_zero]; simp only [hB]; module
    · have : c j q = 1 := by simp [hc, h]
      rw [this, h]; simp only [hB]; module
  have hback : ∀ j i, i < p → p < n - 1 - i + 1 →
      A j (f j (n-1-i)) = (1/2 : ℝ) • (A j (2*i) + A j (2*i+1)) - e j i • B j i := by
    intro j i hi hgt
    have hn : n - 1 - i < n := by omega
    have hfq : f j (n-1-i) = 2*i + 1 - c j i := by
      have h1 : ¬ (n - 1 - i < p) := by omega
      have h2 : n - p ≤ n - 1 - i := by omega
      have h3 : n - 1 - (n - 1 - i) = i := by omega
      simp only [hf, if_neg h1, if_pos h2, h3]
    rw [hfq]
    rcases he1 j i with h | h
    · have : c j i = 0 := by simp [hc, h]
      rw [this, h, Nat.sub_zero]; simp only [hB]; module
    · have : c j i = 1 := by simp [hc, h]
      rw [this, h, Nat.add_sub_cancel]; simp only [hB]; module
  refine ⟨f, hmap, hinj, ?_⟩
  intro m hm
  by_cases hmp : m ≤ p
  · have hrow : ∀ j, ∑ q ∈ range m, A j (f j q) =
        (1/2 : ℝ) • ∑ i ∈ range (2*m), A j i + ∑ i ∈ range m, e j i • B j i := by
      intro j
      rw [← sum_pairs, smul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun q hq => hfront j q (by have := mem_range.mp hq; omega))
    simp only [hrow, sum_add_distrib, ← smul_sum]
    calc ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*m), A j i + ∑ j, ∑ i ∈ range m, e j i • B j i‖
        ≤ ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*m), A j i‖ + ‖∑ j, ∑ i ∈ range m, e j i • B j i‖ :=
          norm_add_le _ _
      _ ≤ (1/2) * U + V := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
          gcongr
          · exact hU _ (by omega)
          · exact hsign m hmp
      _ = U / 2 + V := by ring
  · push Not at hmp
    have hrow : ∀ j, ∑ q ∈ range m, A j (f j q) = ∑ i ∈ range n, A j i -
        ((1/2 : ℝ) • ∑ i ∈ range (2*(n-m)), A j i - ∑ i ∈ range (n-m), e j i • B j i) := by
      intro j
      have hsplit := sum_range_add_sum_Ico (fun q => A j (f j q)) hm
      rw [sum_perm_range n (f j) (hmap j) (hinj j)] at hsplit
      have hT : ∑ q ∈ Ico m n, A j (f j q) = (1/2 : ℝ) • ∑ i ∈ range (2*(n-m)), A j i -
          ∑ i ∈ range (n-m), e j i • B j i := by
        rw [sum_Ico_eq_sum_range, ← sum_range_reflect]
        rw [← sum_pairs, smul_sum, ← sum_sub_distrib]
        refine sum_congr rfl (fun i hi => ?_)
        have hi' := mem_range.mp hi
        have h1 : m + (n - m - 1 - i) = n - 1 - i := by omega
        rw [h1]
        exact hback j i (by omega) (by omega)
      rw [← hsplit, hT]
      abel
    simp only [hrow, sum_sub_distrib, hsum, ← smul_sum, zero_sub, norm_neg]
    calc ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*(n-m)), A j i - ∑ j, ∑ i ∈ range (n-m), e j i • B j i‖
        ≤ ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*(n-m)), A j i‖ +
          ‖∑ j, ∑ i ∈ range (n-m), e j i • B j i‖ := norm_sub_le _ _
      _ ≤ (1/2) * U + V := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
          gcongr
          · exact hU _ (by omega)
          · exact hsign _ (by omega)
      _ = U / 2 + V := by ring

/-- Maximal prefix-sum norm of a family of row permutations. -/
noncomputable def Phi (k n : ℕ) (a : Fin k → Fin n → E) (π : Fin k → Equiv.Perm (Fin n)) : ℝ :=
  (range (n+1)).sup' nonempty_range_add_one
    (fun m => ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i)‖)

theorem le_Phi (k n : ℕ) (a : Fin k → Fin n → E) (π : Fin k → Equiv.Perm (Fin n)) (m : ℕ)
    (hm : m ≤ n) :
    ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i)‖ ≤
      Phi k n a π :=
  Finset.le_sup' (fun m => ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m),
    a j (π j i)‖) (mem_range.mpr (Nat.lt_succ_of_le hm))

end BAR22

open BAR22 in
theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k n : ℕ)
    (a : Fin k → Fin n → E) (L V : ℝ) (hL : ∀ j i, ‖a j i‖ ≤ L) (hsum : ∑ j, ∑ i, a j i = 0)
    (hV : ∀ (p : ℕ) (b : Fin k → Fin p → E), (∀ j i, ‖b j i‖ ≤ L) →
      ∃ ε : Fin k → Fin p → ℝ, (∀ j i, ε j i = 1 ∨ ε j i = -1) ∧ ∀ m : ℕ, m ≤ p →
        ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin p => (i : ℕ) < m), ε j i • b j i‖ ≤ V) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i)‖ ≤ 2 * V := by
  classical
  obtain ⟨π, -, hmin⟩ := Finset.exists_min_image Finset.univ (Phi k n a) Finset.univ_nonempty
  set A : Fin k → ℕ → E := fun j i => if h : i < n then a j (π j ⟨i, h⟩) else 0 with hA
  have hAL : ∀ j i, i < n → ‖A j i‖ ≤ L := by
    intro j i hi
    simp only [hA, dif_pos hi]
    exact hL _ _
  have hrowA : ∀ j m, m ≤ n → ∑ i ∈ range m, A j i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i) := by
    intro j m hm
    rw [sum_fin_filter n m hm]
  have hAsum : ∑ j, ∑ i ∈ range n, A j i = 0 := by
    rw [← hsum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [hrowA j n le_rfl]
    have : Finset.univ.filter (fun i : Fin n => (i : ℕ) < n) = Finset.univ := by
      ext i; simp
    rw [this]
    exact Equiv.sum_comp (π j) (a j)
  have hU : ∀ m ≤ n, ‖∑ j, ∑ i ∈ range m, A j i‖ ≤ Phi k n a π := by
    intro m hm
    simp only [hrowA _ m hm]
    exact le_Phi k n a π m hm
  obtain ⟨f, hmap, hinj, hbnd⟩ := transfer_step k n A L (Phi k n a π) V hAL hAsum hU hV
  let σ : Fin k → Fin n → Fin n := fun j q => ⟨f j q, hmap j q q.2⟩
  have hσinj : ∀ j, Function.Injective (σ j) := by
    intro j q1 q2 h
    exact Fin.ext (hinj j q1 q2 q1.2 q2.2 (congrArg Fin.val h))
  set π' : Fin k → Equiv.Perm (Fin n) := fun j =>
    (Equiv.ofBijective (σ j) (Finite.injective_iff_bijective.mp (hσinj j))).trans (π j) with hπ'
  have hπ'le : Phi k n a π' ≤ Phi k n a π / 2 + V := by
    apply Finset.sup'_le
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hrow : ∀ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π' j i) =
        ∑ q ∈ range m, A j (f j q) := by
      intro j
      rw [sum_fin_filter n m hm']
      refine sum_congr rfl (fun q hq => ?_)
      have hqn : q < n := lt_of_lt_of_le (mem_range.mp hq) hm'
      rw [dif_pos hqn]
      simp only [hA, dif_pos (hmap j q hqn), hπ', Equiv.trans_apply, Equiv.ofBijective_apply, σ]
    simp only [hrow]
    exact hbnd m hm'
  have hle := hmin π' (Finset.mem_univ _)
  refine ⟨π, fun m hm => ?_⟩
  have := le_Phi k n a π m hm
  linarith
