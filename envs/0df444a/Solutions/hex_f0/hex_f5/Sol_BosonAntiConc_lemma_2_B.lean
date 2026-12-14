-- Prove2me | solution 1 for BosonAntiConc.lemma_2_B
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:46:38.901905+00:00
-- url     : https://prove2.me/submissions/11e0fc51-8229-4cac-9840-66929ea58cc5

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

namespace P2M_f0f54c12

variable {m : ℕ}

/-- shifted configuration `T + e_t` -/
def up {n : ℕ} (T : Cfg m n) (t : Fin m) : Cfg m (n+1) :=
  ⟨(T : Fin m → ℕ) + Pi.single t 1, by
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hT := Finset.Nat.mem_antidiagonalTuple.mp T.2
    simp [Finset.sum_add_distrib, hT]⟩

lemma coe_up {n : ℕ} (T : Cfg m n) (t : Fin m) :
    ((up T t : Cfg m (n+1)) : Fin m → ℕ) = (T : Fin m → ℕ) + Pi.single t 1 := rfl

/-- shifted configuration `T - e_s` -/
def down {n : ℕ} (T : Cfg m (n+1)) (s : Fin m) (hs : 1 ≤ (T : Fin m → ℕ) s) : Cfg m n :=
  ⟨(T : Fin m → ℕ) - Pi.single s 1, by
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hT := Finset.Nat.mem_antidiagonalTuple.mp T.2
    have h : (T : Fin m → ℕ) = ((T : Fin m → ℕ) - Pi.single s 1) + Pi.single s 1 := by
      ext j
      by_cases hj : j = s
      · subst hj; simp; omega
      · simp [hj]
    rw [h] at hT
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hT
    simp at hT
    omega⟩

lemma coe_down {n : ℕ} (T : Cfg m (n+1)) (s : Fin m) (hs : 1 ≤ (T : Fin m → ℕ) s) :
    ((down T s hs : Cfg m n) : Fin m → ℕ) = (T : Fin m → ℕ) - Pi.single s 1 := rfl

lemma annih_star {n : ℕ} (s : Fin m) (T : Cfg m n) (S : Cfg m (n+1)) :
    star (annih m n s T S) = annih m n s T S := by
  unfold annih
  split_ifs <;> simp

/-- entries of `a_t a_s†` -/
lemma LHS_entry {n : ℕ} (s t : Fin m) (T T' : Cfg m n) :
    (annih m n t * (annih m n s)ᴴ) T T' =
      ((Real.sqrt (((T : Fin m → ℕ) t : ℝ) + 1) : ℝ) : ℂ) *
        (if (T : Fin m → ℕ) + Pi.single t 1 = (T' : Fin m → ℕ) + Pi.single s 1 then
          ((Real.sqrt ((((T : Fin m → ℕ) + Pi.single t 1 : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (up T t)]
  · simp only [Matrix.conjTranspose_apply, annih_star]
    simp only [annih, coe_up, if_true]
    congr 3
    simp
  · intro S hS
    have : (S : Fin m → ℕ) ≠ (T : Fin m → ℕ) + Pi.single t 1 := by
      intro h
      apply hS
      exact Subtype.ext h
    simp [annih, this]

/-- entries of `b_s† b_t` -/
lemma RHS_entry {n : ℕ} (s t : Fin m) (T T' : Cfg m (n+1)) :
    ((annih m n s)ᴴ * annih m n t) T T' =
      if 1 ≤ (T : Fin m → ℕ) s then
        ((Real.sqrt (((T : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) *
          (if (T' : Fin m → ℕ) = (T : Fin m → ℕ) - Pi.single s 1 + Pi.single t 1 then
            ((Real.sqrt (((T' : Fin m → ℕ) t : ℕ) : ℝ) : ℝ) : ℂ) else 0)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hTs : 1 ≤ (T : Fin m → ℕ) s
  · rw [if_pos hTs, Fintype.sum_eq_single (down T s hTs)]
    · simp only [Matrix.conjTranspose_apply, annih_star]
      unfold annih
      have hTT : (T : Fin m → ℕ) = ((down T s hTs : Cfg m n) : Fin m → ℕ) + Pi.single s 1 := by
        rw [coe_down]
        ext j
        by_cases hj : j = s
        · subst hj; simp; omega
        · simp [hj]
      rw [if_pos hTT]
      have hc : ((T' : Fin m → ℕ) = ((down T s hTs : Cfg m n) : Fin m → ℕ) + Pi.single t 1) ↔
          ((T' : Fin m → ℕ) = (T : Fin m → ℕ) - Pi.single s 1 + Pi.single t 1) := by
        rw [coe_down]
      by_cases h2 : (T' : Fin m → ℕ) = (T : Fin m → ℕ) - Pi.single s 1 + Pi.single t 1
      · rw [if_pos (hc.mpr h2), if_pos h2]
      · rw [if_neg (mt hc.mp h2), if_neg h2]
    · intro U hU
      have hne : (T : Fin m → ℕ) ≠ (U : Fin m → ℕ) + Pi.single s 1 := by
        intro h
        apply hU
        apply Subtype.ext
        rw [coe_down, h]
        ext j
        simp
      simp only [Matrix.conjTranspose_apply, annih_star]
      simp [annih, hne]
  · rw [if_neg hTs]
    apply Finset.sum_eq_zero
    intro U _
    have hne : (T : Fin m → ℕ) ≠ (U : Fin m → ℕ) + Pi.single s 1 := by
      intro h
      apply hTs
      rw [h]
      simp
    simp only [Matrix.conjTranspose_apply, annih_star]
    simp [annih, hne]

lemma cond_iff (T T' : Fin m → ℕ) (s t : Fin m) (hst : s ≠ t) (hT : 1 ≤ T s) :
    T + Pi.single t 1 = T' + Pi.single s 1 ↔ T' = T - Pi.single s 1 + Pi.single t 1 := by
  constructor
  · intro h
    ext j
    have := congrFun h j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] at this ⊢
    split_ifs at this ⊢ <;> subst_vars <;> omega
  · intro h
    ext j
    rw [h]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> subst_vars <;> omega

lemma scalar_identity (T T' : Fin m → ℕ) (s t : Fin m) :
    ((Real.sqrt ((T t : ℝ) + 1) : ℝ) : ℂ) *
        (if T + Pi.single t 1 = T' + Pi.single s 1 then
          ((Real.sqrt (((T + Pi.single t 1 : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) else 0) =
      (if 1 ≤ T s then
        ((Real.sqrt ((T s : ℕ) : ℝ) : ℝ) : ℂ) *
          (if T' = T - Pi.single s 1 + Pi.single t 1 then
            ((Real.sqrt ((T' t : ℕ) : ℝ) : ℝ) : ℂ) else 0)
      else 0) + (if s = t ∧ T = T' then 1 else 0) := by
  have e2 : ∀ a : ℕ, ((Real.sqrt (a : ℝ) : ℝ) : ℂ) * ((Real.sqrt (a : ℝ) : ℝ) : ℂ) = (a : ℂ) := by
    intro a
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  by_cases hst : s = t
  · subst hst
    by_cases hTT : T = T'
    · subst hTT
      simp only [if_true, and_self, Pi.add_apply, Pi.single_eq_same]
      have e1 : ((Real.sqrt ((T s : ℝ) + 1) : ℝ) : ℂ) * ((Real.sqrt ((T s + 1 : ℕ) : ℝ) : ℝ) : ℂ)
          = ((T s : ℕ) : ℂ) + 1 := by
        have := e2 (T s + 1)
        push_cast at this ⊢
        exact this
      rw [e1]
      by_cases hT : 1 ≤ T s
      · have hTT : T = T - Pi.single s 1 + Pi.single s 1 := by
          ext j
          by_cases hj : j = s
          · subst hj; simp; omega
          · simp [hj]
        rw [if_pos hT, if_pos hTT, e2]
      · rw [if_neg hT]
        have : T s = 0 := by omega
        rw [this]
        simp
    · have h1 : T + Pi.single s 1 ≠ T' + Pi.single s 1 := fun h => hTT (add_right_cancel h)
      rw [if_neg h1, if_neg (show ¬ (s = s ∧ T = T') by tauto), mul_zero, add_zero]
      by_cases hT : 1 ≤ T s
      · have h2 : T' ≠ T - Pi.single s 1 + Pi.single s 1 := by
          intro h
          apply hTT
          rw [h]
          ext j
          by_cases hj : j = s
          · subst hj; simp; omega
          · simp [hj]
        rw [if_pos hT, if_neg h2, mul_zero]
      · rw [if_neg hT]
  · rw [if_neg (show ¬ (s = t ∧ T = T') by tauto), add_zero]
    have hTs : (T + Pi.single t 1 : Fin m → ℕ) s = T s := by
      simp [hst]
    rw [hTs]
    by_cases hT : 1 ≤ T s
    · rw [if_pos hT]
      by_cases hc : T' = T - Pi.single s 1 + Pi.single t 1
      · rw [if_pos ((cond_iff T T' s t hst hT).mpr hc), if_pos hc]
        have hT't : T' t = T t + 1 := by
          rw [hc]
          simp [Ne.symm hst]
        rw [hT't]
        push_cast
        ring
      · rw [if_neg (fun h => hc ((cond_iff T T' s t hst hT).mp h)), if_neg hc]
        simp
    · rw [if_neg hT]
      have : T s = 0 := by omega
      rw [this]
      simp

lemma CCR (n : ℕ) (s t : Fin m) :
    annih m (n+1) t * (annih m (n+1) s)ᴴ =
      (annih m n s)ᴴ * annih m n t + (if s = t then (1 : Op m (n+1)) else 0) := by
  ext T T'
  rw [Matrix.add_apply, LHS_entry, RHS_entry]
  have h1 : (if s = t then (1 : Op m (n+1)) else 0) T T' =
      if s = t ∧ (T : Fin m → ℕ) = T' then 1 else 0 := by
    by_cases hst : s = t
    · by_cases hTT : T = T'
      · subst hTT; simp [hst]
      · have : (T : Fin m → ℕ) ≠ T' := fun h => hTT (Subtype.ext h)
        simp [hst, hTT, this]
    · simp [hst]
  rw [h1]
  exact scalar_identity _ _ s t

lemma CCR0 (s t : Fin m) :
    annih m 0 t * (annih m 0 s)ᴴ = (if s = t then (1 : Op m 0) else 0) := by
  ext T T'
  rw [LHS_entry]
  have hT0 : ∀ (U : Cfg m 0) j, (U : Fin m → ℕ) j = 0 := by
    intro U j
    have hU := Finset.Nat.mem_antidiagonalTuple.mp U.2
    exact (Finset.sum_eq_zero_iff.mp hU) j (Finset.mem_univ j)
  have hTT : T = T' := Subtype.ext (funext fun j => by rw [hT0 T j, hT0 T' j])
  have h := scalar_identity (T : Fin m → ℕ) (T' : Fin m → ℕ) s t
  rw [if_neg (show ¬ (1 ≤ (T : Fin m → ℕ) s) by rw [hT0 T s]; omega), zero_add] at h
  rw [h]
  subst hTT
  by_cases hst : s = t
  · simp [hst]
  · simp [hst]

lemma NUM (n : ℕ) :
    ∑ s : Fin m, (annih m n s)ᴴ * annih m n s = ((n+1 : ℕ) : ℂ) • (1 : Op m (n+1)) := by
  ext S S'
  rw [Matrix.sum_apply]
  simp only [RHS_entry]
  rw [Matrix.smul_apply, Matrix.one_apply]
  have e2 : ∀ a : ℕ, ((Real.sqrt (a : ℝ) : ℝ) : ℂ) * ((Real.sqrt (a : ℝ) : ℝ) : ℂ) = (a : ℂ) := by
    intro a
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have hterm : ∀ s, (if 1 ≤ (S : Fin m → ℕ) s then
        ((Real.sqrt (((S : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) *
          (if (S' : Fin m → ℕ) = (S : Fin m → ℕ) - Pi.single s 1 + Pi.single s 1 then
            ((Real.sqrt (((S' : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) else 0)
      else 0) = if S = S' then (((S : Fin m → ℕ) s : ℕ) : ℂ) else 0 := by
    intro s
    by_cases hS : 1 ≤ (S : Fin m → ℕ) s
    · have hSS : (S : Fin m → ℕ) - Pi.single s 1 + Pi.single s 1 = (S : Fin m → ℕ) := by
        ext j
        by_cases hj : j = s
        · subst hj; simp; omega
        · simp [hj]
      rw [if_pos hS, hSS]
      by_cases hc : (S' : Fin m → ℕ) = (S : Fin m → ℕ)
      · have hc' : S = S' := (Subtype.ext hc).symm
        rw [if_pos hc, if_pos hc', hc, e2]
      · have hc' : ¬ S = S' := fun h => hc (by rw [h])
        rw [if_neg hc, if_neg hc', mul_zero]
    · rw [if_neg hS]
      have : (S : Fin m → ℕ) s = 0 := by omega
      rw [this]
      simp
  simp only [hterm]
  by_cases hSS : S = S'
  · simp only [hSS, if_true, smul_eq_mul, mul_one]
    have hS := Finset.Nat.mem_antidiagonalTuple.mp S'.2
    rw [← Nat.cast_sum, hS]
  · simp [hSS]


lemma sector_zero (Y : Op m 0) :
    lowerMap m 0 (raiseMap m 0 Y) = (m : ℂ) • Y := by
  simp only [lowerMap, raiseMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ t, annih m 0 t * (∑ s, (annih m 0 s)ᴴ * Y * annih m 0 s) * (annih m 0 t)ᴴ
      = ∑ s, (annih m 0 t * (annih m 0 s)ᴴ) * Y * (annih m 0 s * (annih m 0 t)ᴴ) := by
    intro t
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [Matrix.mul_assoc]
  simp only [h1, CCR0]
  have h2 : ∀ s t : Fin m, (if s = t then (1 : Op m 0) else 0) * Y * (if t = s then (1 : Op m 0) else 0)
      = if s = t then Y else 0 := by
    intro s t
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst, Ne.symm hst]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

lemma sector_succ (k : ℕ) (Y : Op m (k+1)) :
    lowerMap m (k+1) (raiseMap m (k+1) Y) - raiseMap m k (lowerMap m k Y) =
      ((2 * (k+1) + m : ℕ) : ℂ) • Y := by
  simp only [lowerMap, raiseMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hL : ∀ t, annih m (k+1) t * (∑ s, (annih m (k+1) s)ᴴ * Y * annih m (k+1) s) *
      (annih m (k+1) t)ᴴ = ∑ s, (annih m (k+1) t * (annih m (k+1) s)ᴴ) * Y *
        (annih m (k+1) s * (annih m (k+1) t)ᴴ) := by
    intro t
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [Matrix.mul_assoc]
  have hR : ∀ s, (annih m k s)ᴴ * (∑ t, annih m k t * Y * (annih m k t)ᴴ) * annih m k s
      = ∑ t, ((annih m k s)ᴴ * annih m k t) * Y * ((annih m k t)ᴴ * annih m k s) := by
    intro s
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [Matrix.mul_assoc]
  simp only [hL, hR, CCR]
  have hexp : ∀ s t : Fin m,
      ((annih m k s)ᴴ * annih m k t + (if s = t then (1 : Op m (k+1)) else 0)) * Y *
        ((annih m k t)ᴴ * annih m k s + (if t = s then (1 : Op m (k+1)) else 0)) =
      ((annih m k s)ᴴ * annih m k t) * Y * ((annih m k t)ᴴ * annih m k s) +
        ((if t = s then (annih m k s)ᴴ * annih m k t * Y else 0) +
         ((if s = t then Y * ((annih m k t)ᴴ * annih m k s) else 0) +
          (if s = t then Y else 0))) := by
    intro s t
    by_cases hst : s = t
    · subst hst
      simp only [if_true, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    · simp only [hst, Ne.symm hst, if_false, add_zero]
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun t s => (annih m k s)ᴴ * annih m k t * Y *
    ((annih m k t)ᴴ * annih m k s))]
  have hN := NUM (m := m) k
  have h3 : ∑ t : Fin m, (annih m k t)ᴴ * annih m k t * Y = ((k+1 : ℕ) : ℂ) • Y := by
    rw [← Matrix.sum_mul, hN, Matrix.smul_mul, Matrix.one_mul]
  have h4 : ∑ t : Fin m, Y * ((annih m k t)ᴴ * annih m k t) = ((k+1 : ℕ) : ℂ) • Y := by
    rw [← Matrix.mul_sum, hN, Matrix.mul_smul, Matrix.mul_one]
  rw [h3, h4]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [add_sub_cancel_left]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← add_smul, ← add_smul]
  congr 1
  push_cast
  ring


lemma Rop_lof (n : ℕ) (Y : Op m n) :
    Rop m (DirectSum.lof ℂ ℕ (fun n => Op m n) n Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) (n+1) (raiseMap m n Y) := by
  unfold Rop
  rw [DirectSum.toModule_lof]
  rfl

lemma Lop_lof_succ (k : ℕ) (Y : Op m (k+1)) :
    Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) (k+1) Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) k (lowerMap m k Y) := by
  unfold Lop
  rw [DirectSum.toModule_lof]
  rfl

lemma Lop_lof_zero (Y : Op m 0) :
    Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) 0 Y) = 0 := by
  unfold Lop
  rw [DirectSum.toModule_lof]
  rfl

lemma Hop_lof (n : ℕ) (Y : Op m n) :
    Hop m (DirectSum.lof ℂ ℕ (fun n => Op m n) n Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) n (((2 * n + m : ℕ) : ℂ) • Y) := by
  unfold Hop
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Rop_lof, Lop_lof_succ]
  cases n with
  | zero =>
    rw [Lop_lof_zero, map_zero, sub_zero, sector_zero]
    congr 2
    simp
  | succ k =>
    rw [Lop_lof_succ, Rop_lof, ← map_sub, sector_succ]

lemma HR_rel (m : ℕ) : Hop m * Rop m - Rop m * Hop m = (2 : ℂ) • Rop m := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro Y
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply]
  rw [Rop_lof, Hop_lof, Hop_lof, Rop_lof]
  simp only [map_smul]
  push_cast
  module

lemma HL_rel (m : ℕ) : Hop m * Lop m - Lop m * Hop m = -((2 : ℂ) • Lop m) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro Y
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply, LinearMap.neg_apply]
  cases n with
  | zero =>
    rw [Lop_lof_zero, Hop_lof, Lop_lof_zero]
    simp
  | succ k =>
    rw [Lop_lof_succ, Hop_lof, Hop_lof, Lop_lof_succ]
    simp only [map_smul]
    push_cast
    module

/-- The Lie algebra map `sl₂ → End(𝒲)`. -/
noncomputable def piMap (m : ℕ) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] Module.End ℂ (OpSpace m) where
  toFun x := ((x : Matrix (Fin 2) (Fin 2) ℂ) 0 0) • Hop m +
    ((x : Matrix (Fin 2) (Fin 2) ℂ) 0 1) • Rop m - ((x : Matrix (Fin 2) (Fin 2) ℂ) 1 0) • Lop m
  map_add' x y := by
    have h : ((x + y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (x : Matrix (Fin 2) (Fin 2) ℂ) + (y : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [h]
    simp only [Matrix.add_apply, add_smul]
    abel
  map_smul' c x := by
    have h : ((c • x : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        c • (x : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [h]
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

lemma trace_zero (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  have hx := x.2
  simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two] at hx
  linear_combination hx

end P2M_f0f54c12

theorem solution (m : ℕ) :
    Hop m * Rop m - Rop m * Hop m = (2 : ℂ) • Rop m ∧
      Hop m * Lop m - Lop m * Hop m = -((2 : ℂ) • Lop m) ∧
      Lop m * Rop m - Rop m * Lop m = Hop m ∧
      ∃ π : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] Module.End ℂ (OpSpace m),
        (∀ x y, π ⁅x, y⁆ = π x * π y - π y * π x) ∧
        π sl2e = Rop m ∧ π sl2f = -Lop m ∧ π sl2h = Hop m := by
  refine ⟨P2M_f0f54c12.HR_rel m, P2M_f0f54c12.HL_rel m, rfl, P2M_f0f54c12.piMap m, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hHR := P2M_f0f54c12.HR_rel m
    have hHL := P2M_f0f54c12.HL_rel m
    have hLR : Lop m * Rop m - Rop m * Lop m = Hop m := rfl
    have hx := P2M_f0f54c12.trace_zero x
    have hy := P2M_f0f54c12.trace_zero y
    have hb := LieAlgebra.SpecialLinear.sl_bracket (Fin 2) ℂ x y
    have e00 : ((⁅x, y⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0 -
        (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
      rw [hb]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have e01 : ((⁅x, y⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        2 * ((x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 -
        (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
      rw [hb]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
      ring
    have e10 : ((⁅x, y⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        2 * ((x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 -
        (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
      rw [hb]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
      ring
    apply LinearMap.ext
    intro v
    have hHRv : Hop m (Rop m v) = Rop m (Hop m v) + (2 : ℂ) • Rop m v := by
      have h0 := congrArg (fun f => f v) hHR
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h0
      rw [← h0]
      abel
    have hHLv : Hop m (Lop m v) = Lop m (Hop m v) - (2 : ℂ) • Lop m v := by
      have h0 := congrArg (fun f => f v) hHL
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
        LinearMap.neg_apply] at h0
      rw [sub_eq_add_neg, ← h0]
      abel
    have hLRv : Lop m (Rop m v) = Rop m (Lop m v) + Hop m v := by
      have h0 := congrArg (fun f => f v) hLR
      simp only [LinearMap.sub_apply, Module.End.mul_apply] at h0
      rw [← h0]
      abel
    simp only [P2M_f0f54c12.piMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, map_add, map_sub,
      map_smul]
    rw [e00, e01, e10]
    simp only [hHRv, hHLv, hLRv]
    module
  · simp only [P2M_f0f54c12.piMap, LinearMap.coe_mk, AddHom.coe_mk, sl2e]
    simp
    module
  · simp only [P2M_f0f54c12.piMap, LinearMap.coe_mk, AddHom.coe_mk, sl2f]
    simp
    module
  · simp only [P2M_f0f54c12.piMap, LinearMap.coe_mk, AddHom.coe_mk, sl2h]
    simp
    module
