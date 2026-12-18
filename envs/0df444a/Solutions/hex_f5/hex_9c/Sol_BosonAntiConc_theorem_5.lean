-- Prove2me | solution 1 for BosonAntiConc.theorem_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:48:09.59671+00:00
-- url     : https://prove2.me/submissions/0f8fd454-40d9-4c4e-b59f-c521ba56553b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
import Theorems.hex_6c.hex_af.Thm_BosonAntiConc_proposition_6
import Theorems.hex_7b.hex_96.Thm_BosonAntiConc_proposition_7
import Theorems.hex_5f.hex_ce.Thm_BosonAntiConc_proposition_4
import Theorems.hex_a2.hex_69.Thm_BosonAntiConc_proposition_5
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

namespace T5W312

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


/-! ### The 𝔰𝔩₂ ladder on `𝒲` -/

lemma Rpow_lof (r : ℕ) (Y : Op m r) : ∀ j : ℕ, ∃ Z : Op m (r + j),
    (Rop m ^ j) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) (r + j) Z := by
  intro j
  induction j with
  | zero => exact ⟨Y, by simp⟩
  | succ j ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨raiseMap m (r + j) Z, ?_⟩
    rw [pow_succ', Module.End.mul_apply, hZ, Rop_lof]
    rfl

lemma Hop_Rpow (r : ℕ) (Y : Op m r) (j : ℕ) :
    Hop m ((Rop m ^ j) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) =
      (((2 * (r + j) + m : ℕ) : ℂ)) • (Rop m ^ j) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) := by
  obtain ⟨Z, hZ⟩ := Rpow_lof r Y j
  rw [hZ, Hop_lof, map_smul]

lemma L_of_R (w : OpSpace m) : Lop m (Rop m w) = Hop m w + Rop m (Lop m w) := by
  unfold Hop
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  abel

/-- `L R^{j+1} X = (j+1)(m+2r+j) R^j X` for `X ∈ W_r` with `L X = 0`. -/
lemma ladder (r : ℕ) (Y : Op m r) (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0) :
    ∀ j : ℕ, Lop m ((Rop m ^ (j + 1)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) =
      ((((j + 1) * (m + 2 * r + j) : ℕ) : ℂ)) •
        (Rop m ^ j) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) := by
  intro j
  induction j with
  | zero =>
    rw [pow_one, L_of_R, hL, map_zero, add_zero, pow_zero, Module.End.one_apply]
    have := Hop_Rpow r Y 0
    rw [pow_zero, Module.End.one_apply] at this
    rw [this]
    congr 2
    ring
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, L_of_R, ih, map_smul, Hop_Rpow,
      ← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

lemma of_component (i k : ℕ) (Z : Op m i) (h : i = k) :
    DirectSum.of (fun n => Op m n) k
        (DirectSum.component ℂ ℕ (fun n => Op m n) k (DirectSum.lof ℂ ℕ (fun n => Op m n) i Z)) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) i Z := by
  subst h
  rw [DirectSum.component.lof_self]
  rfl

lemma of_raiseFrom (r k : ℕ) (hrk : r ≤ k) (Y : Op m r) :
    DirectSum.of (fun n => Op m n) k (raiseFrom m r k Y) =
      (Rop m ^ (k - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) := by
  obtain ⟨Z, hZ⟩ := Rpow_lof r Y (k - r)
  have h1 : raiseFrom m r k Y = DirectSum.component ℂ ℕ (fun n => Op m n) k
      ((Rop m ^ (k - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) := rfl
  rw [h1, hZ, of_component (r + (k - r)) k Z (by omega)]

lemma raiseFrom_self (r : ℕ) (Y : Op m r) : raiseFrom m r r Y = Y := by
  have h1 : raiseFrom m r r Y = DirectSum.component ℂ ℕ (fun n => Op m n) r
      ((Rop m ^ (r - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) := rfl
  rw [h1, Nat.sub_self, pow_zero, Module.End.one_apply, DirectSum.component.lof_self]


/-! ### Iterated lowering of raised lowest-weight vectors -/

/-- the product of the ladder scalars -/
def cc (m r p i : ℕ) : ℕ := ∏ t ∈ Finset.range i, ((p - t) * (m + 2 * r + p - t - 1))

lemma Lpow_Rpow (r : ℕ) (Y : Op m r) (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0) :
    ∀ i p : ℕ, i ≤ p → (Lop m ^ i) ((Rop m ^ p) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) =
      ((cc m r p i : ℕ) : ℂ) • (Rop m ^ (p - i)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) := by
  intro i
  induction i with
  | zero => intro p _; simp [cc]
  | succ i ih =>
    intro p hp
    rw [pow_succ', Module.End.mul_apply, ih p (by omega), map_smul]
    obtain ⟨q, hq⟩ : ∃ q, p - i = q + 1 := ⟨p - i - 1, by omega⟩
    rw [hq, ladder r Y hL q, smul_smul]
    have hq' : p - (i + 1) = q := by omega
    rw [hq']
    congr 1
    unfold cc
    rw [Finset.prod_range_succ]
    push_cast
    have e1 : ((p - i : ℕ) : ℂ) = (q : ℂ) + 1 := by rw [hq]; push_cast; ring
    have e2 : ((m + 2 * r + p - i - 1 : ℕ) : ℂ) = (m : ℂ) + 2 * r + q := by
      have : m + 2 * r + p - i - 1 = m + 2 * r + q := by omega
      rw [this]; push_cast; ring
    rw [e1, e2]

lemma Lpow_Rpow_zero (r : ℕ) (Y : Op m r)
    (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0) (p : ℕ) :
    ∀ d : ℕ, (Lop m ^ (p + 1 + d)) ((Rop m ^ p) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) = 0 := by
  intro d
  induction d with
  | zero =>
    rw [add_zero, pow_succ', Module.End.mul_apply, Lpow_Rpow r Y hL p p le_rfl, map_smul,
      Nat.sub_self, pow_zero, Module.End.one_apply, hL, smul_zero]
  | succ d ih =>
    rw [show p + 1 + (d + 1) = (p + 1 + d) + 1 by omega, pow_succ', Module.End.mul_apply, ih,
      map_zero]

lemma of_injective_k (k : ℕ) (A B : Op m k)
    (h : DirectSum.of (fun n => Op m n) k A = DirectSum.of (fun n => Op m n) k B) : A = B :=
  DirectSum.of_injective k h

lemma raiseFrom_succ (r k : ℕ) (hrk : r ≤ k) (Y : Op m r) :
    raiseFrom m r (k + 1) Y = raiseMap m k (raiseFrom m r k Y) := by
  apply of_injective_k
  have h1 := of_raiseFrom r (k + 1) (by omega) Y
  have h2 := of_raiseFrom r k hrk Y
  have h3 : DirectSum.of (fun n => Op m n) (k + 1) (raiseMap m k (raiseFrom m r k Y)) =
      Rop m (DirectSum.of (fun n => Op m n) k (raiseFrom m r k Y)) := (Rop_lof k _).symm
  rw [h1, h3, h2, ← Module.End.mul_apply, ← pow_succ', show k - r + 1 = k + 1 - r by omega]

/-- every element of `λ_r^{(k)}` is a raised lowest-weight vector -/
lemma lam_raised (hm : 2 ≤ m) (r k : ℕ) (hrk : r ≤ k) (X : Op m k) (hX : X ∈ lam m k r) :
    ∃ Y : Op m r, Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0 ∧ X = raiseFrom m r k Y := by
  obtain ⟨h6, _⟩ := BosonAntiConc.proposition_6 m hm
  obtain ⟨_, h7⟩ := BosonAntiConc.proposition_7 m hm
  have hY : ∃ Y ∈ lam m r r, X = raiseFrom m r k Y := by
    rcases lt_or_eq_of_le hrk with hlt | heq
    · rw [h7 r k hlt] at hX
      obtain ⟨Y, hY, hXY⟩ := hX
      exact ⟨Y, hY, hXY.symm⟩
    · subst heq
      exact ⟨X, hX, (raiseFrom_self r X).symm⟩
  obtain ⟨Y, hYmem, rfl⟩ := hY
  refine ⟨Y, ?_, rfl⟩
  cases r with
  | zero => exact Lop_lof_zero Y
  | succ r' =>
    rw [Lop_lof_succ]
    have hk : Y ∈ LinearMap.ker (lowerMap m r') := by rw [h6 r']; exact hYmem
    rw [LinearMap.mem_ker.mp hk, map_zero]

lemma raiseLower_raised (r n j : ℕ) (hrn : r ≤ n) (hjn : j ≤ n) (Y : Op m r)
    (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0) :
    raiseLower m n j (raiseFrom m r n Y) =
      (if r ≤ j then ((cc m r (n - r) (n - j) : ℕ) : ℂ) else 0) • raiseFrom m r n Y := by
  have hlow : lowerFrom m n j (raiseFrom m r n Y) = DirectSum.component ℂ ℕ (fun n => Op m n) j
      ((Lop m ^ (n - j)) (DirectSum.of (fun n => Op m n) n (raiseFrom m r n Y))) := rfl
  unfold raiseLower
  rw [hlow, of_raiseFrom r n hrn Y]
  by_cases hrj : r ≤ j
  · rw [if_pos hrj, Lpow_Rpow r Y hL (n - j) (n - r) (by omega), map_smul, map_smul]
    have hpj : n - r - (n - j) = j - r := by omega
    rw [hpj]
    congr 1
    obtain ⟨Z, hZ⟩ := Rpow_lof r Y (j - r)
    have h1 : raiseFrom m j n (DirectSum.component ℂ ℕ (fun n => Op m n) j
        ((Rop m ^ (j - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y))) =
        DirectSum.component ℂ ℕ (fun n => Op m n) n ((Rop m ^ (n - j))
          (DirectSum.of (fun n => Op m n) j (DirectSum.component ℂ ℕ (fun n => Op m n) j
            ((Rop m ^ (j - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y))))) := rfl
    rw [h1, hZ, of_component (r + (j - r)) j Z (by omega), ← hZ, ← Module.End.mul_apply,
      ← pow_add, show n - j + (j - r) = n - r by omega]
    have h2 : raiseFrom m r n Y = DirectSum.component ℂ ℕ (fun n => Op m n) n
        ((Rop m ^ (n - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) := rfl
    rw [h2]
  · rw [if_neg hrj, zero_smul]
    have : n - j = (n - r) + 1 + (r - j - 1) := by omega
    rw [this, Lpow_Rpow_zero r Y hL (n - r) (r - j - 1), map_zero, map_zero]

lemma cc_eq_alpha (hm : 1 ≤ m) (r n j : ℕ) (hrj : r ≤ j) (hjn : j ≤ n) :
    ((cc m r (n - r) (n - j) : ℕ) : ℝ) = alpha m n r j := by
  have hc : cc m r (n - r) (n - j) =
      (n - r).descFactorial (n - j) * (m + n + r - 1).descFactorial (n - j) := by
    unfold cc
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Nat.descFactorial_eq_prod_range]
    · rw [Nat.descFactorial_eq_prod_range]
      apply Finset.prod_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      omega
  unfold alpha
  rw [hc]
  have h1 : (j - r).factorial * (n - r).descFactorial (n - j) = (n - r).factorial := by
    have := Nat.factorial_mul_descFactorial (show n - j ≤ n - r by omega)
    rw [show n - r - (n - j) = j - r by omega] at this
    exact this
  have h2 : (j + m + r - 1).factorial * (m + n + r - 1).descFactorial (n - j) =
      (m + n + r - 1).factorial := by
    have := Nat.factorial_mul_descFactorial (show n - j ≤ m + n + r - 1 by omega)
    rw [show m + n + r - 1 - (n - j) = j + m + r - 1 by omega] at this
    exact this
  rw [← h1, ← h2]
  have hp1 : ((j - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hp2 : ((j + m + r - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp

/-! ### Hilbert–Schmidt geometry of the components -/

lemma hsEquiv_apply {n : ℕ} (A : Op m n) (p : Cfg m n × Cfg m n) :
    (hsEquiv m n A) p = A p.1 p.2 := rfl

lemma hs_inner {n : ℕ} (A B : Op m n) :
    inner ℂ (hsEquiv m n A) (hsEquiv m n B) = (Aᴴ * B).trace := by
  rw [PiLp.inner_apply]
  simp only [hsEquiv_apply, RCLike.inner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [mul_comm]
  rfl

lemma trace_swap {n : ℕ} (A B : Op m n) : (Aᴴ * B).trace = star ((Bᴴ * A).trace) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma lam_raise_mem (hm : 2 ≤ m) (s k : ℕ) (hsk : s ≤ k) (Y : Op m s) (hY : Y ∈ lam m s s) :
    raiseFrom m s k Y ∈ lam m k s := by
  obtain ⟨_, h7⟩ := BosonAntiConc.proposition_7 m hm
  rcases lt_or_eq_of_le hsk with hlt | heq
  · rw [h7 s k hlt]
    exact Submodule.mem_map_of_mem hY
  · subst heq
    rw [raiseFrom_self]
    exact hY

/-- `X ∈ λ_s^{(k)}` is `R^{k-s} Y` with `Y ∈ λ_s^{(s)}` and `L Y = 0` -/
lemma lam_raised' (hm : 2 ≤ m) (s k : ℕ) (hsk : s ≤ k) (X : Op m k) (hX : X ∈ lam m k s) :
    ∃ Y : Op m s, Y ∈ lam m s s ∧
      Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) s Y) = 0 ∧ X = raiseFrom m s k Y := by
  obtain ⟨h6, _⟩ := BosonAntiConc.proposition_6 m hm
  obtain ⟨_, h7⟩ := BosonAntiConc.proposition_7 m hm
  have hY : ∃ Y ∈ lam m s s, X = raiseFrom m s k Y := by
    rcases lt_or_eq_of_le hsk with hlt | heq
    · rw [h7 s k hlt] at hX
      obtain ⟨Y, hY, hXY⟩ := hX
      exact ⟨Y, hY, hXY.symm⟩
    · subst heq
      exact ⟨X, hX, (raiseFrom_self s X).symm⟩
  obtain ⟨Y, hYmem, rfl⟩ := hY
  obtain ⟨Y', hL, hXY⟩ := lam_raised hm s k hsk (raiseFrom m s k Y) hX
  refine ⟨Y, hYmem, ?_, rfl⟩
  cases s with
  | zero => exact Lop_lof_zero Y
  | succ s' =>
    rw [Lop_lof_succ]
    have hk : Y ∈ LinearMap.ker (lowerMap m s') := by rw [h6 s']; exact hYmem
    rw [LinearMap.mem_ker.mp hk, map_zero]

/-- `L R` acts as a scalar on `λ_s^{(k)}` -/
lemma LR_scalar (hm : 2 ≤ m) (s k : ℕ) (hsk : s ≤ k) (X : Op m k) (hX : X ∈ lam m k s) :
    ∃ c : ℂ, lowerMap m k (raiseMap m k X) = c • X := by
  obtain ⟨Y, _, hL, rfl⟩ := lam_raised' hm s k hsk X hX
  refine ⟨((((k - s) + 1) * (m + 2 * s + (k - s)) : ℕ) : ℂ), ?_⟩
  apply of_injective_k
  have h1 : DirectSum.of (fun n => Op m n) k (lowerMap m k (raiseMap m k (raiseFrom m s k Y))) =
      Lop m (Rop m (DirectSum.of (fun n => Op m n) k (raiseFrom m s k Y))) := by
    have e := Lop_lof_succ k (raiseMap m k (raiseFrom m s k Y))
    have e2 := Rop_lof k (raiseFrom m s k Y)
    rw [show DirectSum.of (fun n => Op m n) k (raiseFrom m s k Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) k (raiseFrom m s k Y) from rfl, e2, e]
    rfl
  have hs : ∀ (c : ℂ) (Z : Op m k), DirectSum.of (fun n => Op m n) k (c • Z) =
      c • DirectSum.of (fun n => Op m n) k Z :=
    fun c Z => (DirectSum.lof ℂ ℕ (fun n => Op m n) k).map_smul c Z
  rw [h1, hs, of_raiseFrom s k hsk Y, ← Module.End.mul_apply (Rop m), ← pow_succ',
    ladder s Y hL (k - s)]

/-- an element of `λ_s^{(n+1)}`, `s ≤ n`, is `R_n` of an element of `λ_s^{(n)}` -/
lemma lam_lower (hm : 2 ≤ m) (s n : ℕ) (hsn : s ≤ n) (X : Op m (n + 1))
    (hX : X ∈ lam m (n + 1) s) : ∃ W ∈ lam m n s, X = raiseMap m n W := by
  obtain ⟨Y, hY, _, rfl⟩ := lam_raised' hm s (n + 1) (by omega) X hX
  exact ⟨raiseFrom m s n Y, lam_raise_mem hm s n hsn Y hY, raiseFrom_succ s n hsn Y⟩

theorem lam_orth (hm : 2 ≤ m) : ∀ n : ℕ, ∀ r r' : ℕ, r ≤ n → r' ≤ n → r ≠ r' →
    ∀ X ∈ lam m n r, ∀ X' ∈ lam m n r', (Xᴴ * X').trace = 0 := by
  obtain ⟨h6, _⟩ := BosonAntiConc.proposition_6 m hm
  intro n
  induction n with
  | zero =>
    intro r r' hr hr' hne
    exact absurd (by omega : r = r') hne
  | succ n ih =>
    intro r r' hr hr' hne X hX X' hX'
    obtain ⟨hperp, _, _, _⟩ := BosonAntiConc.proposition_5 m n
    -- elements of the kernel are orthogonal to the range
    have hkr : ∀ K ∈ LinearMap.ker (lowerMap m n), ∀ W : Op m n,
        ((raiseMap m n W)ᴴ * K).trace = 0 := by
      intro K hK W
      have hmem : hsEquiv m (n + 1) K ∈
          ((LinearMap.range (raiseMap m n)).map (hsEquiv m (n + 1)).toLinearMap)ᗮ := by
        rw [← hperp]
        exact Submodule.mem_map_of_mem hK
      rw [Submodule.mem_orthogonal] at hmem
      have := hmem (hsEquiv m (n + 1) (raiseMap m n W))
        (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ W))
      rwa [hs_inner] at this
    by_cases hr1 : r = n + 1
    · subst hr1
      have hr'n : r' ≤ n := by omega
      have hK : X ∈ LinearMap.ker (lowerMap m n) := by rw [h6 n]; exact hX
      obtain ⟨W', _, rfl⟩ := lam_lower hm r' n hr'n X' hX'
      rw [trace_swap, hkr X hK W', star_zero]
    · by_cases hr1' : r' = n + 1
      · subst hr1'
        have hrn : r ≤ n := by omega
        have hK : X' ∈ LinearMap.ker (lowerMap m n) := by rw [h6 n]; exact hX'
        obtain ⟨W, _, rfl⟩ := lam_lower hm r n hrn X hX
        exact hkr X' hK W
      · have hrn : r ≤ n := by omega
        have hr'n : r' ≤ n := by omega
        obtain ⟨W, hW, rfl⟩ := lam_lower hm r n hrn X hX
        obtain ⟨W', hW', rfl⟩ := lam_lower hm r' n hr'n X' hX'
        obtain ⟨c, hc⟩ := LR_scalar hm r' n hr'n W' hW'
        rw [← BosonAntiConc.proposition_4 m n W (raiseMap m n W'), hc, Matrix.mul_smul,
          Matrix.trace_smul, ih r r' hrn hr'n hne W hW W' hW', smul_zero]

theorem lam_span (hm : 2 ≤ m) : ∀ n : ℕ, ∀ X : Op m n, ∃ f : ℕ → Op m n,
    (∀ r ≤ n, f r ∈ lam m n r) ∧ X = ∑ r ∈ Finset.range (n + 1), f r := by
  obtain ⟨h6, h60⟩ := BosonAntiConc.proposition_6 m hm
  intro n
  induction n with
  | zero =>
    intro X
    refine ⟨fun _ => X, ?_, by simp⟩
    intro r hr
    have : r = 0 := by omega
    subst this
    rw [h60]
    exact Submodule.mem_top
  | succ n ih =>
    intro X
    obtain ⟨_, hcompl, _, _⟩ := BosonAntiConc.proposition_5 m n
    have hX : X ∈ LinearMap.ker (lowerMap m n) ⊔ LinearMap.range (raiseMap m n) := by
      rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hX
    obtain ⟨W, rfl⟩ := LinearMap.mem_range.mp hz
    obtain ⟨g, hg, hW⟩ := ih W
    refine ⟨fun r => if r = n + 1 then y else raiseMap m n (g r), ?_, ?_⟩
    · intro r hr
      by_cases hr1 : r = n + 1
      · subst hr1
        simp only [if_true]
        rw [← h6 n]
        exact hy
      · simp only [hr1, if_false]
        have hrn : r ≤ n := by omega
        obtain ⟨Y, hY, _, hgr⟩ := lam_raised' hm r n hrn (g r) (hg r hrn)
        rw [hgr, ← raiseFrom_succ r n hrn Y]
        exact lam_raise_mem hm r (n + 1) (by omega) Y hY
    · rw [Finset.sum_range_succ]
      simp only [eq_self_iff_true, if_true]
      rw [← hyz, hW, map_sum, add_comm y]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [if_neg (by omega)]

/-! ### The projections and Theorem 4 -/

lemma proj_apply {n k : ℕ} (O : Op m n) :
    proj m n k O = (hsEquiv m n).symm
      (((lam m n k).map (hsEquiv m n).toLinearMap).starProjection (hsEquiv m n O)) := rfl

lemma proj_eq (hm : 2 ≤ m) (n j : ℕ) (hjn : j ≤ n) (O : Op m n) (f : ℕ → Op m n)
    (hf : ∀ r ≤ n, f r ∈ lam m n r) (hO : O = ∑ r ∈ Finset.range (n + 1), f r) :
    proj m n j O = f j := by
  rw [proj_apply]
  have hst : ((lam m n j).map (hsEquiv m n).toLinearMap).starProjection (hsEquiv m n O) =
      hsEquiv m n (f j) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.mem_map_of_mem (hf j hjn)
    · intro w hw
      obtain ⟨X', hX', rfl⟩ := hw
      have hsplit : O - f j = ∑ r ∈ (Finset.range (n + 1)).erase j, f r := by
        rw [hO, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : j < n + 1)),
          add_sub_cancel_left]
      rw [← map_sub, hsplit]
      change inner ℂ (hsEquiv m n (∑ r ∈ (Finset.range (n + 1)).erase j, f r))
        (hsEquiv m n X') = 0
      rw [hs_inner, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
      apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_erase, Finset.mem_range] at hr
      exact lam_orth hm n r j (by omega) hjn hr.1 (f r) (hf r (by omega)) X' hX'
  rw [hst, LinearEquiv.symm_apply_apply]

lemma raiseLower_eq (m n j : ℕ) (O : Op m n) :
    raiseLower m n j O = ((raiseFrom m j n) ∘ₗ (lowerFrom m n j)) O := rfl


/-! ### The bilinear trace form `tr(XY)` -/

/-- `tr(R(W) K) = tr(W L(K))` -/
lemma trace_raise_mul {k : ℕ} (W : Op m k) (K : Op m (k + 1)) :
    (raiseMap m k W * K).trace = (W * lowerMap m k K).trace := by
  simp only [raiseMap, lowerMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum,
    Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- explicit form of `L R` on `λ_s^{(k)}` -/
lemma LR_explicit (s k : ℕ) (hsk : s ≤ k) (Y : Op m s)
    (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) s Y) = 0) :
    lowerMap m k (raiseMap m k (raiseFrom m s k Y)) =
      ((((k - s) + 1) * (m + 2 * s + (k - s)) : ℕ) : ℂ) • raiseFrom m s k Y := by
  apply of_injective_k
  have h1 : DirectSum.of (fun n => Op m n) k (lowerMap m k (raiseMap m k (raiseFrom m s k Y))) =
      Lop m (Rop m (DirectSum.of (fun n => Op m n) k (raiseFrom m s k Y))) := by
    have e := Lop_lof_succ k (raiseMap m k (raiseFrom m s k Y))
    have e2 := Rop_lof k (raiseFrom m s k Y)
    rw [show DirectSum.of (fun n => Op m n) k (raiseFrom m s k Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) k (raiseFrom m s k Y) from rfl, e2, e]
    rfl
  have hs : ∀ (c : ℂ) (Z : Op m k), DirectSum.of (fun n => Op m n) k (c • Z) =
      c • DirectSum.of (fun n => Op m n) k Z :=
    fun c Z => (DirectSum.lof ℂ ℕ (fun n => Op m n) k).map_smul c Z
  rw [h1, hs, of_raiseFrom s k hsk Y, ← Module.End.mul_apply (Rop m), ← pow_succ',
    ladder s Y hL (k - s)]

lemma cc_succ_diag (s p : ℕ) :
    cc m s (p + 1) (p + 1) = ((p + 1) * (m + 2 * s + p)) * cc m s p p := by
  unfold cc
  rw [Finset.prod_range_succ']
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    congr 1
    · omega
    · omega

lemma trace_sq_raise (s : ℕ) (Y : Op m s)
    (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) s Y) = 0) :
    ∀ p : ℕ, ((raiseFrom m s (s + p) Y) * (raiseFrom m s (s + p) Y)).trace =
      ((cc m s p p : ℕ) : ℂ) * (Y * Y).trace := by
  intro p
  induction p with
  | zero => simp [raiseFrom_self, cc]
  | succ p ih =>
    rw [show s + (p + 1) = (s + p) + 1 by omega, raiseFrom_succ s (s + p) (by omega) Y,
      trace_raise_mul, LR_explicit s (s + p) (by omega) Y hL, Matrix.mul_smul, Matrix.trace_smul,
      ih, cc_succ_diag, smul_eq_mul]
    rw [show s + p - s = p by omega]
    push_cast
    ring

theorem lam_orthB (hm : 2 ≤ m) : ∀ n : ℕ, ∀ r r' : ℕ, r ≤ n → r' ≤ n → r ≠ r' →
    ∀ X ∈ lam m n r, ∀ X' ∈ lam m n r', (X * X').trace = 0 := by
  obtain ⟨h6, _⟩ := BosonAntiConc.proposition_6 m hm
  intro n
  induction n with
  | zero =>
    intro r r' hr hr' hne
    exact absurd (by omega : r = r') hne
  | succ n ih =>
    intro r r' hr hr' hne X hX X' hX'
    have hkr : ∀ K ∈ LinearMap.ker (lowerMap m n), ∀ W : Op m n,
        (raiseMap m n W * K).trace = 0 := by
      intro K hK W
      rw [trace_raise_mul, LinearMap.mem_ker.mp hK, Matrix.mul_zero, Matrix.trace_zero]
    by_cases hr1 : r = n + 1
    · subst hr1
      have hr'n : r' ≤ n := by omega
      have hK : X ∈ LinearMap.ker (lowerMap m n) := by rw [h6 n]; exact hX
      obtain ⟨W', _, rfl⟩ := lam_lower hm r' n hr'n X' hX'
      rw [Matrix.trace_mul_comm]
      exact hkr X hK W'
    · by_cases hr1' : r' = n + 1
      · subst hr1'
        have hrn : r ≤ n := by omega
        have hK : X' ∈ LinearMap.ker (lowerMap m n) := by rw [h6 n]; exact hX'
        obtain ⟨W, _, rfl⟩ := lam_lower hm r n hrn X hX
        exact hkr X' hK W
      · have hrn : r ≤ n := by omega
        have hr'n : r' ≤ n := by omega
        obtain ⟨W, hW, rfl⟩ := lam_lower hm r n hrn X hX
        obtain ⟨W', hW', rfl⟩ := lam_lower hm r' n hr'n X' hX'
        obtain ⟨c, hc⟩ := LR_scalar hm r' n hr'n W' hW'
        rw [trace_raise_mul, hc, Matrix.mul_smul, Matrix.trace_smul,
          ih r r' hrn hr'n hne W hW W' hW', smul_zero]

/-- `tr((Σ c_r Z_r)²) = Σ c_r² tr(Z_r²)` for components `Z_r ∈ λ_r^{(l)}` -/
lemma trace_sq_sum (hm : 2 ≤ m) (l : ℕ) (c : ℕ → ℂ) (Z : ℕ → Op m l)
    (hZ : ∀ r ≤ l, Z r ∈ lam m l r) :
    ((∑ r ∈ Finset.range (l + 1), c r • Z r) * (∑ r ∈ Finset.range (l + 1), c r • Z r)).trace =
      ∑ r ∈ Finset.range (l + 1), c r ^ 2 * (Z r * Z r).trace := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single r]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_smul,
      smul_eq_mul]
    ring
  · intro s hs hsr
    rw [Finset.mem_range] at hs
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      lam_orthB hm l r s (by omega) (by omega) (Ne.symm hsr) (Z r) (hZ r (by omega)) (Z s)
        (hZ s (by omega)), smul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hr) h

/-! ### The alternating sum -/

lemma poch_nat (N k : ℕ) : poch (N : ℝ) k = ((N.ascFactorial k : ℕ) : ℝ) := by
  unfold poch
  rw [← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial]

/-- the `d`-th finite difference of a polynomial of degree `d - 1` vanishes -/
lemma fd_vanish (a : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℝ) ^ (d - i) * (d.choose i : ℝ) *
      ∏ s ∈ Finset.range (d - 1), ((i : ℝ) + (a + s)) = 0 := by
  set P : Polynomial ℝ := ∏ s ∈ Finset.range (d - 1), (Polynomial.X + Polynomial.C (a + s))
    with hPdef
  have hdeg : P.natDegree < d := by
    have h1 : P.natDegree ≤ ∑ s ∈ Finset.range (d - 1),
        (Polynomial.X + Polynomial.C (a + (s : ℝ))).natDegree := Polynomial.natDegree_prod_le _ _
    have h2 : ∀ s ∈ Finset.range (d - 1),
        (Polynomial.X + Polynomial.C (a + (s : ℝ))).natDegree = 1 :=
      fun s _ => Polynomial.natDegree_X_add_C _
    rw [Finset.sum_congr rfl h2] at h1
    simp at h1
    omega
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (R := ℝ) hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h0
  rw [← h0]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_eq_mul, hPdef, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add, nsmul_eq_mul,
    mul_one]
  push_cast
  ring

lemma term_formula (hm : 2 ≤ m) (r d i n : ℕ) (hi : i ≤ d) (hd : 1 ≤ d) (hjn : r + d ≤ n) :
    (-1 : ℝ) ^ (r + d - (r + i)) /
        (((r + d - (r + i)).factorial : ℝ) * poch (((r + d : ℕ) : ℝ) + ((r + i : ℕ) : ℝ) + m - 1)
          (r + d - (r + i))) *
        alpha m n r (r + i) ^ 2 * alpha m (r + i) r r =
      (((n - r).factorial : ℝ) * ((m + n + r - 1).factorial : ℝ)) ^ 2 /
          (((m + 2 * r - 1).factorial : ℝ) * (d.factorial : ℝ) *
            ((2 * (r + d) + m - 2).factorial : ℝ)) *
        ((-1 : ℝ) ^ (d - i) * (d.choose i : ℝ) *
          ∏ s ∈ Finset.range (d - 1), ((i : ℝ) + ((m + 2 * r : ℕ) + s))) := by
  have e1 : r + d - (r + i) = d - i := by omega
  rw [e1]
  -- the Pochhammer symbol as an ascending factorial
  have hN : ((r + d : ℕ) : ℝ) + ((r + i : ℕ) : ℝ) + m - 1 =
      ((r + d + (r + i) + m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hN, poch_nat]
  -- the product as an ascending factorial
  have hQ : ∏ s ∈ Finset.range (d - 1), ((i : ℝ) + ((m + 2 * r : ℕ) + s)) =
      (((m + 2 * r + i).ascFactorial (d - 1) : ℕ) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    apply Finset.prod_congr rfl
    intro s _
    ring
  rw [hQ]
  -- factorial identities
  have F1 : (d.choose i) * i.factorial * (d - i).factorial = d.factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have F2 : (m + 2 * r + i - 1).factorial * (m + 2 * r + i).ascFactorial (d - 1) =
      (r + d + (r + i) + m - 2).factorial := by
    have := Nat.factorial_mul_ascFactorial (m + 2 * r + i - 1) (d - 1)
    rw [show m + 2 * r + i - 1 + 1 = m + 2 * r + i by omega,
      show m + 2 * r + i - 1 + (d - 1) = r + d + (r + i) + m - 2 by omega] at this
    exact this
  have F3 : (r + d + (r + i) + m - 2).factorial *
      (r + d + (r + i) + m - 1).ascFactorial (d - i) = (2 * (r + d) + m - 2).factorial := by
    have := Nat.factorial_mul_ascFactorial (r + d + (r + i) + m - 2) (d - i)
    rw [show r + d + (r + i) + m - 2 + 1 = r + d + (r + i) + m - 1 by omega,
      show r + d + (r + i) + m - 2 + (d - i) = 2 * (r + d) + m - 2 by omega] at this
    exact this
  -- the coefficients
  have hA1 : alpha m n r (r + i) = (((n - r).factorial : ℝ) * ((m + n + r - 1).factorial : ℝ)) /
      ((i.factorial : ℝ) * ((m + 2 * r + i - 1).factorial : ℝ)) := by
    unfold alpha
    rw [show r + i - r = i by omega, show r + i + m + r - 1 = m + 2 * r + i - 1 by omega]
    push_cast
    ring
  have hA2 : alpha m (r + i) r r = ((i.factorial : ℝ) * ((m + 2 * r + i - 1).factorial : ℝ)) /
      ((m + 2 * r - 1).factorial : ℝ) := by
    unfold alpha
    rw [show r + i - r = i by omega, show m + (r + i) + r - 1 = m + 2 * r + i - 1 by omega,
      show r - r = 0 by omega, show r + m + r - 1 = m + 2 * r - 1 by omega]
    push_cast
    ring
  rw [hA1, hA2]
  -- substitute the factorial identities
  have F1r : ((d.choose i : ℕ) : ℝ) * (i.factorial : ℝ) * ((d - i).factorial : ℝ) =
      (d.factorial : ℝ) := by exact_mod_cast F1
  have F2r : ((m + 2 * r + i - 1).factorial : ℝ) * (((m + 2 * r + i).ascFactorial (d - 1) : ℕ) : ℝ) =
      ((r + d + (r + i) + m - 2).factorial : ℝ) := by exact_mod_cast F2
  have F3r : ((r + d + (r + i) + m - 2).factorial : ℝ) *
      (((r + d + (r + i) + m - 1).ascFactorial (d - i) : ℕ) : ℝ) =
      ((2 * (r + d) + m - 2).factorial : ℝ) := by exact_mod_cast F3
  rw [← F3r, ← F2r, ← F1r]
  have h1 : ((i.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : (((d - i).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : (((m + 2 * r + i - 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have h4 : (((m + 2 * r - 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have h5 : (((m + 2 * r + i).ascFactorial (d - 1) : ℕ) : ℝ) ≠ 0 := by
    have := Nat.ascFactorial_pos (m + 2 * r + i - 1) (d - 1)
    rw [show m + 2 * r + i - 1 + 1 = m + 2 * r + i by omega] at this
    exact_mod_cast this.ne'
  have h6 : (((r + d + (r + i) + m - 1).ascFactorial (d - i) : ℕ) : ℝ) ≠ 0 := by
    have := Nat.ascFactorial_pos (r + d + (r + i) + m - 2) (d - i)
    rw [show r + d + (r + i) + m - 2 + 1 = r + d + (r + i) + m - 1 by omega] at this
    exact_mod_cast this.ne'
  have h7 : (((d.choose i) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  field_simp

lemma comb_vanish (hm : 2 ≤ m) (r j n : ℕ) (hrj : r < j) (hjn : j ≤ n) :
    ∑ l ∈ Finset.range (j + 1), (if r ≤ l then
      (-1 : ℝ) ^ (j - l) / (((j - l).factorial : ℝ) * poch ((j : ℝ) + l + m - 1) (j - l)) *
        alpha m n r l ^ 2 * alpha m l r r else 0) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = r + d := ⟨j - r, by omega⟩
  have hd : 1 ≤ d := by omega
  rw [← Finset.sum_range_add_sum_Ico _ (show r ≤ r + d + 1 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.range r) (fun l hl => by
    rw [Finset.mem_range] at hl; rw [if_neg (by omega)])]
  rw [zero_add, Finset.sum_Ico_eq_sum_range, show r + d + 1 - r = d + 1 by omega]
  have hterm : ∀ i ∈ Finset.range (d + 1), (if r ≤ r + i then
      (-1 : ℝ) ^ (r + d - (r + i)) / (((r + d - (r + i)).factorial : ℝ) *
        poch (((r + d : ℕ) : ℝ) + ((r + i : ℕ) : ℝ) + m - 1) (r + d - (r + i))) *
        alpha m n r (r + i) ^ 2 * alpha m (r + i) r r else 0) =
      (((n - r).factorial : ℝ) * ((m + n + r - 1).factorial : ℝ)) ^ 2 /
          (((m + 2 * r - 1).factorial : ℝ) * (d.factorial : ℝ) *
            ((2 * (r + d) + m - 2).factorial : ℝ)) *
        ((-1 : ℝ) ^ (d - i) * (d.choose i : ℝ) *
          ∏ s ∈ Finset.range (d - 1), ((i : ℝ) + ((m + 2 * r : ℕ) + s))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_pos (by omega)]
    exact term_formula hm r d i n (by omega) hd hjn
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, fd_vanish _ d hd, mul_zero]

lemma trace_sq_raise' (s k : ℕ) (hsk : s ≤ k) (Y : Op m s)
    (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) s Y) = 0) :
    ((raiseFrom m s k Y) * (raiseFrom m s k Y)).trace =
      ((cc m s (k - s) (k - s) : ℕ) : ℂ) * (Y * Y).trace := by
  obtain ⟨p, rfl⟩ : ∃ p, k = s + p := ⟨k - s, by omega⟩
  rw [trace_sq_raise s Y hL p, show s + p - s = p by omega]

lemma lowerFrom_raised (r n l : ℕ) (hrn : r ≤ n) (hln : l ≤ n) (Y : Op m r)
    (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0) :
    lowerFrom m n l (raiseFrom m r n Y) =
      (if r ≤ l then ((cc m r (n - r) (n - l) : ℕ) : ℂ) else 0) • raiseFrom m r l Y := by
  have hlow : lowerFrom m n l (raiseFrom m r n Y) = DirectSum.component ℂ ℕ (fun n => Op m n) l
      ((Lop m ^ (n - l)) (DirectSum.of (fun n => Op m n) n (raiseFrom m r n Y))) := rfl
  rw [hlow, of_raiseFrom r n hrn Y]
  by_cases hrl : r ≤ l
  · rw [if_pos hrl, Lpow_Rpow r Y hL (n - l) (n - r) (by omega), map_smul,
      show n - r - (n - l) = l - r by omega]
    rfl
  · rw [if_neg hrl, zero_smul]
    have : n - l = (n - r) + 1 + (r - l - 1) := by omega
    rw [this, Lpow_Rpow_zero r Y hL (n - r) (r - l - 1), map_zero]

lemma sum_extend {M : Type} [AddCommMonoid M] (l j : ℕ) (hlj : l ≤ j) (g : ℕ → M) :
    ∑ r ∈ Finset.range (l + 1), g r = ∑ r ∈ Finset.range (j + 1), (if r ≤ l then g r else 0) := by
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

end T5W312

open T5W312 in
/-- **Theorem 5** (Hilbert–Schmidt norms of the irreducible components). -/
theorem solution (m n j : ℕ) (hm : 2 ≤ m) (hj : j ≤ n) (O : Op m n) (hO : O.IsHermitian) :
    ((proj m n j O) ^ 2).trace =
      ((alpha m n j j : ℝ) : ℂ)⁻¹ *
        ∑ l ∈ Finset.range (j + 1),
          ((((-1 : ℝ) ^ (j - l)) /
            (((j - l).factorial : ℝ) * poch ((j : ℝ) + l + m - 1) (j - l)) : ℝ) : ℂ) *
            gk m n l O := by
  obtain ⟨f, hf, hO'⟩ := lam_span hm n O
  have hY : ∀ r : ℕ, ∃ Y : Op m r, r ≤ n → (Y ∈ lam m r r ∧
      Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0 ∧ f r = raiseFrom m r n Y) := by
    intro r
    by_cases hr : r ≤ n
    · obtain ⟨Y, h1, h2, h3⟩ := lam_raised' hm r n hr (f r) (hf r hr)
      exact ⟨Y, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Y hYp using hY
  have hm1 : 1 ≤ m := by omega
  -- the left-hand side
  have hLHS : ((proj m n j O) ^ 2).trace = ((alpha m n j j : ℝ) : ℂ) * ((Y j) * (Y j)).trace := by
    rw [proj_eq hm n j hj O f hf hO', sq, (hYp j hj).2.2,
      trace_sq_raise' j n hj (Y j) (hYp j hj).2.1, ← cc_eq_alpha hm1 j n j le_rfl hj]
    push_cast
    rfl
  -- the purities
  have hg : ∀ l ≤ n, gk m n l O = ∑ r ∈ Finset.range (l + 1),
      ((alpha m n r l : ℝ) : ℂ) ^ 2 * ((alpha m l r r : ℝ) : ℂ) * ((Y r) * (Y r)).trace := by
    intro l hl
    have hlow : lowerFrom m n l O = ∑ r ∈ Finset.range (l + 1),
        ((cc m r (n - r) (n - l) : ℕ) : ℂ) • raiseFrom m r l (Y r) := by
      rw [hO', map_sum]
      have h1 : ∀ r ∈ Finset.range (n + 1), lowerFrom m n l (f r) =
          (if r ≤ l then ((cc m r (n - r) (n - l) : ℕ) : ℂ) • raiseFrom m r l (Y r) else 0) := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [(hYp r (by omega)).2.2, lowerFrom_raised r n l (by omega) hl (Y r) (hYp r (by omega)).2.1]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, ← sum_extend l n hl]
    unfold gk
    rw [hlow, sq, trace_sq_sum hm l _ _ (fun r hr =>
      lam_raise_mem hm r l hr (Y r) (hYp r (by omega)).1)]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    rw [trace_sq_raise' r l (by omega) (Y r) (hYp r (by omega)).2.1,
      ← cc_eq_alpha hm1 r n l (by omega) hl, ← cc_eq_alpha hm1 r l r le_rfl (by omega)]
    push_cast
    ring
  -- the right-hand side
  have hRHS : ∑ l ∈ Finset.range (j + 1),
      ((((-1 : ℝ) ^ (j - l)) /
        (((j - l).factorial : ℝ) * poch ((j : ℝ) + l + m - 1) (j - l)) : ℝ) : ℂ) * gk m n l O =
      ∑ r ∈ Finset.range (j + 1), ((Y r) * (Y r)).trace *
        ((∑ l ∈ Finset.range (j + 1), (if r ≤ l then
          (-1 : ℝ) ^ (j - l) / (((j - l).factorial : ℝ) * poch ((j : ℝ) + l + m - 1) (j - l)) *
            alpha m n r l ^ 2 * alpha m l r r else 0) : ℝ) : ℂ) := by
    have h1 : ∀ l ∈ Finset.range (j + 1),
        ((((-1 : ℝ) ^ (j - l)) /
          (((j - l).factorial : ℝ) * poch ((j : ℝ) + l + m - 1) (j - l)) : ℝ) : ℂ) * gk m n l O =
        ∑ r ∈ Finset.range (j + 1), ((Y r) * (Y r)).trace *
          (((if r ≤ l then
            (-1 : ℝ) ^ (j - l) / (((j - l).factorial : ℝ) * poch ((j : ℝ) + l + m - 1) (j - l)) *
              alpha m n r l ^ 2 * alpha m l r r else 0) : ℝ) : ℂ) := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [hg l (by omega), sum_extend l j (by omega), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs
      · push_cast; ring
      · simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.mul_sum]
    push_cast
    rfl
  rw [hLHS, hRHS, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero (fun r hr => by
    rw [Finset.mem_range] at hr
    rw [comb_vanish hm r j n hr hj, Complex.ofReal_zero, mul_zero])]
  rw [zero_add]
  -- the diagonal term
  have hdiag : (∑ l ∈ Finset.range (j + 1), (if j ≤ l then
      (-1 : ℝ) ^ (j - l) / (((j - l).factorial : ℝ) * poch ((j : ℝ) + l + m - 1) (j - l)) *
        alpha m n j l ^ 2 * alpha m l j j else 0)) = alpha m n j j ^ 2 * alpha m j j j := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun l hl => by
      rw [Finset.mem_range] at hl; rw [if_neg (by omega)])]
    rw [zero_add, if_pos le_rfl, Nat.sub_self, pow_zero, Nat.factorial_zero]
    unfold poch
    simp
  have hajj : alpha m j j j = 1 := by
    unfold alpha
    rw [Nat.sub_self]
    have : ((0 : ℕ).factorial * (m + j + j - 1).factorial : ℕ) =
        ((0 : ℕ).factorial * (j + m + j - 1).factorial : ℕ) := by
      rw [show m + j + j - 1 = j + m + j - 1 by omega]
    rw [this, div_self]
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  rw [hdiag, hajj, mul_one]
  have hα : ((alpha m n j j : ℝ) : ℂ) ≠ 0 := by
    unfold alpha
    have h1 : (((n - j).factorial * (m + n + j - 1).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    have h2 : (((j - j).factorial * (j + m + j - 1).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    exact_mod_cast div_ne_zero h1 h2
  push_cast
  field_simp
