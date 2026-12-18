-- Prove2me | solution 1 for CalibMechDesign.growingBlockQuotas
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:07:30.592479+00:00
-- url     : https://prove2.me/submissions/964f5578-a61b-4cfb-8e68-763e57a23099

import Theorems.hex_3b.hex_27.Thm_CalibMechDesign_fractionalBlockQuotas

open CalibMechDesign Finset

theorem solution {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) :
    ∃ D : (t : ℕ) → (Fin (t+1) → Θ) → Θ → ℝ, (∀ t h, D t h ∈ stdSimplex ℝ Θ) ∧
      (∀ (x : ℕ → Θ) (T : ℕ) (j : Θ),
        |(∑ t ∈ range T, D t (fun i => x i.val) j) - T * f j| ≤ 2 * (T.sqrt : ℝ) + 1) ∧
      ∀ (x : ℕ → Θ) (k i : ℕ), i < 2*k+1 →
        (∀ j, (∑ l ∈ range (i+1), if x (k*k+l) = j then (1:ℝ) else 0) ≤ (2*k+1:ℕ) * f j) →
        ∀ j, D (k*k+i) (fun l => x l.val) j = if x (k*k+i) = j then 1 else 0 := by
  classical
  choose B hB hfull hgood using fractionalBlockQuotas f hf
  let K (n : ℕ) := n * n
  let N (n : ℕ) := 2*n+1
  have hK (n) : K (n+1) = K n + N n := by dsimp [K,N]; ring
  have hindex (k i) (hi : i < N k) : (K k+i).sqrt = k := by
    symm; apply Nat.eq_sqrt.mpr
    exact ⟨Nat.le_add_right _ _,by change K k + i < K (k+1); rw [hK]; omega⟩
  have hstart (t) : K t.sqrt ≤ t := Nat.sqrt_le t
  have hend (t) : t < K t.sqrt + N t.sqrt := by rw [← hK]; exact Nat.lt_succ_sqrt t
  let D (t : ℕ) (h : Fin (t+1) → Θ) :=
    B (N t.sqrt) (t-K t.sqrt) (fun i => h ⟨K t.sqrt+i.val,by have := hstart t; omega⟩) (h (Fin.last t))
  have hb (x : ℕ → Θ) (k i) (hi : i < N k) :
      D (K k+i) (fun l => x l.val) =
        B (N k) i (fun l => x (K k+l.val)) (x (K k+i)) := by
    unfold D
    have hsub : K k + i - K (K k+i).sqrt = i := by rw [hindex k i hi,Nat.add_sub_cancel_left]
    simp only [hindex k i hi,Fin.val_last]
    exact congrArg (fun n => B (N k) n (fun l => x (K k+l.val)) (x (K k+i))) hsub
  have he (x : ℕ → Θ) (k j) :
      (∑ i ∈ range (N k), D (K k+i) (fun l => x l.val) j) = N k * f j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [fun i : Fin (N k) => hb x k i.val i.isLt]
    exact hfull (N k) (fun i => x (K k+i.val)) j
  have hcum (x : ℕ → Θ) (k j) :
      (∑ t ∈ range (K k), D t (fun l => x l.val) j) = K k * f j := by
    induction k with
    | zero => simp [K]
    | succ k ih => rw [hK,sum_range_add,ih,he]; push_cast; ring
  have hD (t h) : D t h ∈ stdSimplex ℝ Θ := hB .. 
  refine ⟨D,hD,?_,?_⟩
  · intro x T j
    let k := T.sqrt
    let i := T-K k
    have hT : K k+i = T := Nat.add_sub_of_le (hstart T)
    have hi : (i : ℝ) ≤ 2*(k:ℝ)+1 := by exact_mod_cast (show i ≤ 2*k+1 from by have he : T < K k + (2*k+1) := hend T; dsimp [i]; omega)
    have he' : (∑ t ∈ range T, D t (fun l => x l.val) j) =
        K k * f j + ∑ l ∈ range i, D (K k+l) (fun l => x l.val) j := by
      conv_lhs => rw [← hT,sum_range_add,hcum]
    have hz : (0:ℝ) ≤ ∑ l ∈ range i, D (K k+l) (fun l => x l.val) j := sum_nonneg fun l _ => (hD (K k+l) (fun i => x i.val)).1 j
    have hu : (∑ l ∈ range i, D (K k+l) (fun l => x l.val) j) ≤ i := by
      simpa using sum_le_sum (s := range i) (g := fun _ => (1:ℝ)) (fun l _ => (stdSimplex_subset_Icc ℝ (hD (K k+l) (fun l => x l.val))).2 j)
    have hfr := (stdSimplex_subset_Icc ℝ hf).2 j
    rw [he']; have hnat : (T:ℝ) = K k + (i:ℝ) := by exact_mod_cast hT.symm
    change f j ≤ (1:ℝ) at hfr
    change (i:ℝ) ≤ 2*(T.sqrt:ℝ)+1 at hi
    rw [hnat,add_mul]; apply abs_le.mpr
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hfr (Nat.cast_nonneg i)],by nlinarith [mul_nonneg (Nat.cast_nonneg i : 0 ≤ (i:ℝ)) (hf.1 j)]⟩
  · intro x k i hi h j
    change D (K k+i) (fun l => x l.val) j = _
    rw [hb x k i hi]
    apply hgood _ _ _ _ hi
    intro b
    have h' := h b
    rw [sum_range_succ,← Fin.sum_univ_eq_sum_range (fun l => if x (k*k+l) = b then (1:ℝ) else 0) i] at h'
    exact h'
