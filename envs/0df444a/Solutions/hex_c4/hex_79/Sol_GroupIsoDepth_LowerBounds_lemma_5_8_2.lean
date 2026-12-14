-- Prove2me | solution 2 for GroupIsoDepth.LowerBounds.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:19:36.644912+00:00
-- url     : https://prove2.me/submissions/9030ceeb-f02d-4e6e-bfd2-b1e13c96d2c5

import Mathlib
import Definitions.hex_bd.hex_d4.Def_LiftSAParity_CNF
import Definitions.hex_5b.hex_b3.Def_GroupIsoDepth_LowerBounds_CayleyTables
import Definitions.hex_de.hex_5f.Def_GroupIsoDepth_LowerBounds_MatrixGroup
import Definitions.hex_d4.hex_60.Def_GroupIsoDepth_LowerBounds_RowCubes

open LiftSAParity

open GroupIsoDepth.LowerBounds

namespace P2M_c47952e0

lemma bitsum_lt : ∀ (n : ℕ) (f : Fin n → ZMod 2), (∑ i : Fin n, (f i).val * 2 ^ (i : ℕ)) < 2 ^ n
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have h1 := bitsum_lt n (fun i => f i.castSucc)
    have h2 : (f (Fin.last n)).val ≤ 1 := by
      have := ZMod.val_lt (f (Fin.last n)); omega
    simp only [Fin.val_castSucc, Fin.val_last] at *
    calc _ < 2 ^ n + 1 * 2 ^ n := by
          apply Nat.add_lt_add_of_lt_of_le h1; exact Nat.mul_le_mul_right _ h2
      _ = 2 ^ (n+1) := by ring

lemma zmod2_testBit_zero (x : ZMod 2) : x.val.testBit 0 = decide (x = 1) := by
  revert x; decide

lemma zmod2_testBit_pos (x : ZMod 2) (m : ℕ) (hm : 0 < m) : x.val.testBit m = false := by
  apply Nat.testBit_eq_false_of_lt
  have := ZMod.val_lt x
  have : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

lemma bitsum_testBit : ∀ (n : ℕ) (f : Fin n → ZMod 2) (j : ℕ),
    (∑ i : Fin n, (f i).val * 2 ^ (i : ℕ)).testBit j =
      if h : j < n then decide (f ⟨j, h⟩ = 1) else false
  | 0, f, j => by simp
  | n + 1, f, j => by
    rw [Fin.sum_univ_castSucc]
    have h1 := bitsum_lt n (fun i => f i.castSucc)
    have ih := bitsum_testBit n (fun i => f i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last] at h1 ih ⊢
    rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ h1]
    by_cases hj : j < n
    · rw [if_pos hj, ih, dif_pos hj, dif_pos (Nat.lt_succ_of_lt hj)]
      rfl
    · rw [if_neg hj]
      by_cases hjn : j = n
      · subst hjn
        rw [Nat.sub_self, dif_pos (Nat.lt_succ_self j), zmod2_testBit_zero]
        rfl
      · rw [dif_neg (by omega)]
        exact zmod2_testBit_pos _ _ (by omega)

lemma label_testBit {k : ℕ} {M : Matrix (Fin k) (Fin k) (ZMod 2)} (g : GM M) (b : ℕ) :
    (GM.label g).testBit b = if h : b < k then decide (g.u ⟨b, h⟩ = 1)
      else if h' : b - k < k then decide (g.z ⟨b - k, h'⟩ = 1) else false := by
  unfold GM.label
  have hA := bitsum_lt k g.u
  have e : (∑ j : Fin k, (g.z j).val * 2 ^ (k + (j : ℕ))) =
      2 ^ k * ∑ j : Fin k, (g.z j).val * 2 ^ (j : ℕ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
  rw [e, add_comm, Nat.testBit_two_pow_mul_add _ hA]
  by_cases hb : b < k
  · rw [if_pos hb, dif_pos hb, bitsum_testBit, dif_pos hb]
  · rw [if_neg hb, dif_neg hb, bitsum_testBit]

lemma pairBits_cases (k r : ℕ) (v : PairVar (4 ^ k)) :
    (∃ c : Bool, ∀ M : Matrix (Fin k) (Fin k) (ZMod 2), pairBits M (Ir0 k r) v = c) ∨
    (∃ (j : Fin k) (w : Fin k → ZMod 2) (z0 : ZMod 2), ∀ M : Matrix (Fin k) (Fin k) (ZMod 2),
       pairBits M (Ir0 k r) v = decide (z0 + M j ⬝ᵥ w = 1)) := by
  obtain ⟨t, a, a', b⟩ := v
  by_cases ht : t = 0
  · let U0 : ℕ → (Fin k → ZMod 2) := fun x i => if x.testBit i then 1 else 0
    let Z0 : ℕ → (Fin k → ZMod 2) := fun x j => if x.testBit (k + j) then 1 else 0
    have key : ∀ M : Matrix (Fin k) (Fin k) (ZMod 2), pairBits M (Ir0 k r) (t, a, a', b) =
        (if h : (b:ℕ) < k then decide ((U0 a + U0 a') ⟨b, h⟩ = 1)
         else if h' : (b:ℕ) - k < k then
           decide ((Z0 a + Z0 a' + M.mulVec (U0 a * U0 a')) ⟨b - k, h'⟩ = 1) else false) := by
      intro M
      simp only [pairBits, ht, if_true, cayleyBits]
      rw [label_testBit]
      rfl
    by_cases hb : (b:ℕ) < k
    · left; exact ⟨_, fun M => by rw [key M, dif_pos hb]⟩
    · by_cases hb' : (b:ℕ) - k < k
      · right
        refine ⟨⟨b - k, hb'⟩, U0 a * U0 a', (Z0 a + Z0 a') ⟨b - k, hb'⟩, fun M => ?_⟩
        rw [key M, dif_neg hb, dif_pos hb']
        rfl
      · left; exact ⟨false, fun M => by rw [key M, dif_neg hb, dif_neg hb']⟩
  · left
    exact ⟨cayleyBits (Ir0 k r) (a, a', b), fun M => by simp [pairBits, ht]⟩

/-- The level set `{x | x ⬝ᵥ w = s}` as an affine subspace. -/
def levelSet {k : ℕ} (w : Fin k → ZMod 2) (s : ZMod 2) :
    AffineSubspace (ZMod 2) (Fin k → ZMod 2) where
  carrier := {x | x ⬝ᵥ w = s}
  smul_vsub_vadd_mem' := by
    intro c p1 p2 p3 h1 h2 h3
    simp only [Set.mem_setOf_eq, vsub_eq_sub, vadd_eq_add] at *
    rw [add_dotProduct, smul_dotProduct, sub_dotProduct, h1, h2, h3]
    simp

lemma mem_levelSet {k : ℕ} (w : Fin k → ZMod 2) (s : ZMod 2) (x : Fin k → ZMod 2) :
    x ∈ levelSet w s ↔ x ⬝ᵥ w = s := Iff.rfl

lemma zmod2_aux (z0 y : ZMod 2) (bb : Bool) :
    (decide (z0 + y = 1) ≠ bb) ↔ y = (if bb then -z0 else 1 - z0) := by
  revert z0 y bb; decide

lemma literal_rowCube (k r : ℕ) (l : PairVar (4 ^ k) × Bool) :
    ∃ B : Fin k → AffineSubspace (ZMod 2) (Fin k → ZMod 2),
      {M : Matrix (Fin k) (Fin k) (ZMod 2) | pairBits M (Ir0 k r) l.1 ≠ l.2} = rowCube B := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; exact absurd l.1.2.2.2.isLt (by simp)
    · exact h
  rcases pairBits_cases k r l.1 with ⟨c, hc⟩ | ⟨j, w, z0, hj⟩
  · by_cases hcl : c = l.2
    · refine ⟨fun _ => ⊥, ?_⟩
      ext M
      simp only [Set.mem_setOf_eq, hc, hcl, ne_eq, not_true_eq_false, false_iff, rowCube]
      intro h
      exact absurd (h ⟨0, hk⟩) (AffineSubspace.notMem_bot _ _ _)
    · refine ⟨fun _ => ⊤, ?_⟩
      ext M
      simp [rowCube, hc, hcl]
  · refine ⟨fun i => if i = j then levelSet w (if l.2 then -z0 else 1 - z0) else ⊤, ?_⟩
    ext M
    simp only [Set.mem_setOf_eq, rowCube, hj]
    constructor
    · intro h i
      by_cases hi : i = j
      · subst hi
        rw [if_pos rfl, mem_levelSet]
        exact (zmod2_aux _ _ _).mp h
      · rw [if_neg hi]; exact AffineSubspace.mem_top _ _ _
    · intro h
      have := h j
      rw [if_pos rfl, mem_levelSet] at this
      exact (zmod2_aux _ _ _).mpr this

end P2M_c47952e0

theorem solution (r k : ℕ) (hrk : r ≤ k) (C : Clause (PairVar (4 ^ k))) :
    ∃ A : Fin k → AffineSubspace (ZMod 2) (Fin k → ZMod 2),
      {M : Matrix (Fin k) (Fin k) (ZMod 2) | Falsifies (pairBits M (Ir0 k r)) C} = rowCube A := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⊤, ?_⟩
    ext M
    simp [Falsifies, rowCube]
  | insert l C hl ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := P2M_c47952e0.literal_rowCube k r l
    refine ⟨fun j => B j ⊓ A j, ?_⟩
    ext M
    have h1 := Set.ext_iff.mp hA M
    have h2 := Set.ext_iff.mp hB M
    simp only [Set.mem_setOf_eq, rowCube] at h1 h2 ⊢
    simp only [Falsifies, Finset.mem_insert, forall_eq_or_imp, AffineSubspace.mem_inf_iff] at h1 ⊢
    constructor
    · rintro ⟨ha, hb⟩ j
      exact ⟨h2.mp ha j, h1.mp hb j⟩
    · intro h
      exact ⟨h2.mpr fun j => (h j).1, h1.mpr fun j => (h j).2⟩
