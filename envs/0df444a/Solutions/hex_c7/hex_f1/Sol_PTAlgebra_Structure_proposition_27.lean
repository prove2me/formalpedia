-- Prove2me | solution 1 for PTAlgebra.Structure.proposition_27
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:33:28.669412+00:00
-- url     : https://prove2.me/submissions/8aa870e4-d237-4c6a-ac9f-effe2f3dc8f6

import Mathlib
import Definitions.hex_0e.hex_d9.Def_PTAlgebra_Structure_Defs

open PTAlgebra.Structure
open PTCommutant.OperatorBasis
open QAlgorithms.Schur
open scoped Matrix

namespace P2M_c7f17475

variable {d : ℕ}

local notation "V" => tensorPermutation

lemma V_mul_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (y z : Fin n → Fin d) : (V d n π * X) y z = X (y ∘ π) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π)]
  · simp [tensorPermutation, Function.comp_assoc]
  · intro w _ hw
    have : ¬ (y = w ∘ π.symm) := by
      intro h; apply hw; rw [h]; funext i; simp
    simp [tensorPermutation, this]
  · simp

lemma mul_V_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (y z : Fin n → Fin d) : (X * V d n π) y z = X y (z ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (z ∘ π.symm)]
  · simp [tensorPermutation]
  · intro w _ hw
    simp [tensorPermutation, hw]
  · simp

lemma V_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : V d n (σ * τ) = V d n σ * V d n τ := by
  ext y x
  rw [V_mul_apply]
  simp only [tensorPermutation, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro h; rw [h]; funext i; simp [Equiv.Perm.mul_def]
  · intro h; funext i
    have := congrFun h (σ.symm i)
    simpa [Equiv.Perm.mul_def] using this

lemma V_one {n : ℕ} : V d n 1 = 1 := by
  ext y x; rfl

lemma ptLast_one {k : ℕ} : ptLast (1 : Op d (k + 1)) = 1 := by
  ext x y
  simp only [ptLast, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    funext i
    by_cases hi : i = Fin.last k
    · subst hi
      have := congrFun h' (Fin.last k)
      simp at this
      exact this.symm
    · have := congrFun h' i
      simpa [Function.update_of_ne hi] using this

lemma ptLast_V_mul {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (hσ : σ (Fin.last k) = Fin.last k)
    (Y : Op d (k + 1)) : ptLast (V d (k + 1) σ * Y) = V d (k + 1) σ * ptLast Y := by
  ext x y
  simp only [ptLast, Matrix.of_apply, V_mul_apply]
  congr 1
  · have := Function.update_comp_eq_of_injective x σ.injective (Fin.last k) (y (Fin.last k))
    rw [hσ] at this
    exact this
  · simp [hσ]

lemma ptLast_mul_V {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (hσ : σ (Fin.last k) = Fin.last k)
    (Y : Op d (k + 1)) : ptLast (Y * V d (k + 1) σ) = ptLast Y * V d (k + 1) σ := by
  have hσ' : σ.symm (Fin.last k) = Fin.last k := by
    rw [Equiv.symm_apply_eq]; exact hσ.symm
  ext x y
  simp only [ptLast, Matrix.of_apply, mul_V_apply]
  congr 1
  · simp [hσ']
  · have := Function.update_comp_eq_of_injective y σ.symm.injective (Fin.last k) (x (Fin.last k))
    rw [hσ'] at this
    exact this

lemma ptLast_V {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (hσ : σ (Fin.last k) = Fin.last k) :
    ptLast (V d (k + 1) σ) = V d (k + 1) σ := by
  have := ptLast_V_mul (d := d) σ hσ 1
  rwa [mul_one, ptLast_one, mul_one] at this


variable {m : ℕ}

/-- the site `n-1` (0-based index `m`) -/
def pm (m : ℕ) : Fin (m + 2) := ⟨m, by omega⟩

lemma pm_ne_last : pm m ≠ Fin.last (m + 1) := by
  intro h; have := congrArg Fin.val h; simp [pm] at this

/-- `C = V'((n-1 n))` -/
noncomputable def Cmat (d m : ℕ) : Op d (m + 2) := ptLast (V d (m + 2) (swapLast m))

/-- the predicate describing the support of `C` -/
def Cpred (x y : Site d (m + 2)) : Prop :=
  x (pm m) = x (Fin.last (m + 1)) ∧ y (pm m) = y (Fin.last (m + 1)) ∧
    ∀ j, j ≠ pm m → j ≠ Fin.last (m + 1) → x j = y j

instance (x y : Site d (m + 2)) : Decidable (Cpred x y) := by
  unfold Cpred; infer_instance

lemma swapLast_eq : swapLast m = Equiv.swap (pm m) (Fin.last (m + 1)) := rfl

lemma C_apply (x y : Site d (m + 2)) : Cmat d m x y = if Cpred x y then 1 else 0 := by
  have hne := (pm_ne_last (m := m))
  have key : (Function.update x (Fin.last (m + 1)) (y (Fin.last (m + 1))) =
      Function.update y (Fin.last (m + 1)) (x (Fin.last (m + 1))) ∘ (swapLast m).symm) ↔
      Cpred x y := by
    rw [swapLast_eq, Equiv.symm_swap]
    constructor
    · intro h'
      refine ⟨?_, ?_, ?_⟩
      · have := congrFun h' (pm m)
        simp only [Function.comp_apply, Equiv.swap_apply_left, Function.update_self,
          Function.update_of_ne hne] at this
        exact this
      · have := congrFun h' (Fin.last (m + 1))
        simp only [Function.comp_apply, Equiv.swap_apply_right, Function.update_self,
          Function.update_of_ne hne] at this
        exact this.symm
      · intro j hj2 hj1
        have := congrFun h' j
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj2 hj1,
          Function.update_of_ne hj1] at this
        exact this
    · rintro ⟨h1, h2, h3⟩
      funext j
      simp only [Function.comp_apply]
      by_cases hj1 : j = Fin.last (m + 1)
      · subst hj1
        rw [Equiv.swap_apply_right, Function.update_self, Function.update_of_ne hne]
        exact h2.symm
      by_cases hj2 : j = pm m
      · subst hj2
        rw [Equiv.swap_apply_left, Function.update_self, Function.update_of_ne hne]
        exact h1
      rw [Equiv.swap_apply_of_ne_of_ne hj2 hj1, Function.update_of_ne hj1,
        Function.update_of_ne hj1]
      exact h3 j hj2 hj1
  simp only [Cmat, ptLast, tensorPermutation, Matrix.of_apply]
  exact if_congr key rfl rfl

/-- the vector `x` with sites `n-1, n` both set to `t` -/
def u (x : Site d (m + 2)) (t : Fin d) : Site d (m + 2) :=
  Function.update (Function.update x (pm m) t) (Fin.last (m + 1)) t

lemma u_last (x : Site d (m + 2)) (t : Fin d) : u x t (Fin.last (m + 1)) = t := by
  simp [u]

lemma u_pm (x : Site d (m + 2)) (t : Fin d) : u x t (pm m) = t := by
  simp [u, Function.update_of_ne (pm_ne_last (m := m))]

lemma u_other (x : Site d (m + 2)) (t : Fin d) (j : Fin (m + 2)) (hj2 : j ≠ pm m)
    (hj1 : j ≠ Fin.last (m + 1)) : u x t j = x j := by
  simp [u, Function.update_of_ne hj1, Function.update_of_ne hj2]

lemma sum_C (x : Site d (m + 2)) (g : Site d (m + 2) → ℂ) :
    ∑ y, Cmat d m x y * g y =
      if x (pm m) = x (Fin.last (m + 1)) then ∑ t : Fin d, g (u x t) else 0 := by
  by_cases hx : x (pm m) = x (Fin.last (m + 1))
  · rw [if_pos hx]
    have key : ∀ y, Cmat d m x y * g y = ∑ t : Fin d, if y = u x t then g y else 0 := by
      intro y
      rw [C_apply]
      by_cases hP : Cpred x y
      · rw [if_pos hP, one_mul]
        rw [Finset.sum_eq_single (y (Fin.last (m + 1)))]
        · rw [if_pos]
          obtain ⟨_, h2, h3⟩ := hP
          funext j
          by_cases hj1 : j = Fin.last (m + 1)
          · subst hj1; rw [u_last]
          by_cases hj2 : j = pm m
          · subst hj2; rw [u_pm]; exact h2
          rw [u_other x _ j hj2 hj1]; exact (h3 j hj2 hj1).symm
        · intro t _ ht
          rw [if_neg]
          intro hy; apply ht; rw [hy, u_last]
        · simp
      · rw [if_neg hP, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro t _
        rw [if_neg]
        intro hy
        apply hP
        subst hy
        refine ⟨hx, by rw [u_pm, u_last], ?_⟩
        intro j hj2 hj1
        rw [u_other x t j hj2 hj1]
    rw [Finset.sum_congr rfl (fun y _ => key y), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_ite_eq']
    simp
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro y _
    rw [C_apply, if_neg]
    · simp
    · intro h; exact hx h.1

lemma Cpred_u (x z : Site d (m + 2)) (t : Fin d) (hx : x (pm m) = x (Fin.last (m + 1))) :
    Cpred (u x t) z ↔ Cpred x z := by
  constructor
  · rintro ⟨_, h2, h3⟩
    refine ⟨hx, h2, fun j hj2 hj1 => ?_⟩
    rw [← h3 j hj2 hj1, u_other x t j hj2 hj1]
  · rintro ⟨_, h2, h3⟩
    refine ⟨by rw [u_pm, u_last], h2, fun j hj2 hj1 => ?_⟩
    rw [u_other x t j hj2 hj1]; exact h3 j hj2 hj1

lemma C_mul_C : Cmat d m * Cmat d m = (d : ℂ) • Cmat d m := by
  ext x z
  rw [Matrix.mul_apply, sum_C, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : x (pm m) = x (Fin.last (m + 1))
  · rw [if_pos hx]
    simp only [C_apply, Cpred_u x z _ hx]
    simp
  · rw [if_neg hx, C_apply, if_neg]
    · simp
    · intro h; exact hx h.1

lemma C_V_C (c : Fin (m + 2)) (hc2 : c ≠ pm m) (hc1 : c ≠ Fin.last (m + 1)) :
    Cmat d m * V d (m + 2) (Equiv.swap c (pm m)) * Cmat d m = Cmat d m := by
  ext x z
  rw [mul_assoc, Matrix.mul_apply]
  simp only [V_mul_apply]
  rw [sum_C]
  by_cases hx : x (pm m) = x (Fin.last (m + 1))
  · rw [if_pos hx, Finset.sum_eq_single (x c)]
    · have : u x (x c) ∘ (Equiv.swap c (pm m)) = u x (x c) := by
        funext j
        simp only [Function.comp_apply]
        by_cases hjc : j = c
        · subst hjc; rw [Equiv.swap_apply_left, u_pm, u_other x _ j hc2 hc1]
        by_cases hjp : j = pm m
        · subst hjp; rw [Equiv.swap_apply_right, u_pm, u_other x _ c hc2 hc1]
        rw [Equiv.swap_apply_of_ne_of_ne hjc hjp]
      rw [this, C_apply, C_apply]
      simp only [Cpred_u x z _ hx]
    · intro t _ ht
      rw [C_apply, if_neg]
      rintro ⟨h1, _, _⟩
      apply ht
      simp only [Function.comp_apply, Equiv.swap_apply_right] at h1
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hc1) (pm_ne_last (m := m)).symm, u_last,
        u_other x t c hc2 hc1] at h1
      exact h1.symm
    · simp
  · rw [if_neg hx, C_apply, if_neg]
    intro h; exact hx h.1


local notation "LL" => Fin.last (m + 1)

lemma ptLast_V_mul' (σ : Equiv.Perm (Fin (m + 2))) (hσ : σ LL = LL) (Y : Op d (m + 2)) :
    ptLast (V d (m + 2) σ * Y) = V d (m + 2) σ * ptLast Y := ptLast_V_mul (k := m + 1) σ hσ Y

lemma ptLast_mul_V' (σ : Equiv.Perm (Fin (m + 2))) (hσ : σ LL = LL) (Y : Op d (m + 2)) :
    ptLast (Y * V d (m + 2) σ) = ptLast Y * V d (m + 2) σ := ptLast_mul_V (k := m + 1) σ hσ Y

lemma ptLast_V' (σ : Equiv.Perm (Fin (m + 2))) (hσ : σ LL = LL) :
    ptLast (V d (m + 2) σ) = V d (m + 2) σ := ptLast_V (k := m + 1) σ hσ

lemma V_comm_C (π : Equiv.Perm (Fin (m + 2))) (h1 : π (pm m) = pm m) (h2 : π LL = LL) :
    V d (m + 2) π * Cmat d m = Cmat d m * V d (m + 2) π := by
  unfold Cmat
  rw [← ptLast_V_mul π h2, ← ptLast_mul_V π h2, ← V_mul, ← V_mul]
  congr 2
  rw [swapLast_eq, Equiv.mul_swap_eq_swap_mul, h1, h2]

lemma VCV_eq (π1 π2 : Equiv.Perm (Fin (m + 2))) (h1 : π1 LL = LL) (h2 : π2 LL = LL) :
    ptLast (V d (m + 2) (π1 * swapLast m * π2)) = V d (m + 2) π1 * Cmat d m * V d (m + 2) π2 := by
  rw [V_mul, V_mul, mul_assoc, ptLast_V_mul' _ h1, ptLast_mul_V' _ h2, Cmat, ← mul_assoc]

/-- generators `V(π₁) C V(π₂)` of `M` -/
def Gset (d m : ℕ) : Set (Op d (m + 2)) :=
  {X | ∃ π1 π2 : Equiv.Perm (Fin (m + 2)), π1 (Fin.last (m + 1)) = Fin.last (m + 1) ∧
    π2 (Fin.last (m + 1)) = Fin.last (m + 1) ∧ X = V d (m + 2) π1 * Cmat d m * V d (m + 2) π2}

lemma mem_Gset_of_ne (τ : Equiv.Perm (Fin (m + 2))) (hτ : τ LL ≠ LL) :
    ptLast (V d (m + 2) τ) ∈ Gset d m := by
  set b := τ LL with hb
  have hbp : LL ≠ b := fun h => hτ h.symm
  refine ⟨Equiv.swap (pm m) b, swapLast m * Equiv.swap (pm m) b * τ, ?_, ?_, ?_⟩
  · exact Equiv.swap_apply_of_ne_of_ne (pm_ne_last (m := m)).symm hbp
  · simp only [Equiv.Perm.mul_apply]
    rw [← hb, Equiv.swap_apply_right, swapLast_eq, Equiv.swap_apply_left]
  · have hτeq : τ = Equiv.swap (pm m) b * swapLast m * (swapLast m * Equiv.swap (pm m) b * τ) := by
      rw [mul_assoc, ← mul_assoc (swapLast m), ← mul_assoc (swapLast m), swapLast_eq,
        Equiv.swap_mul_self, one_mul, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    have h1 : (Equiv.swap (pm m) b) LL = LL :=
      Equiv.swap_apply_of_ne_of_ne (pm_ne_last (m := m)).symm hbp
    have h2 : (swapLast m * Equiv.swap (pm m) b * τ) LL = LL := by
      simp only [Equiv.Perm.mul_apply]
      rw [← hb, Equiv.swap_apply_right, swapLast_eq, Equiv.swap_apply_left]
    conv_lhs => rw [hτeq]
    exact VCV_eq _ _ h1 h2

lemma Gset_subset (X : Op d (m + 2)) (hX : X ∈ Gset d m) :
    ∃ τ : {τ : Equiv.Perm (Fin (m + 2)) // τ LL ≠ LL}, X = ptLast (V d (m + 2) τ.1) := by
  obtain ⟨π1, π2, h1, h2, rfl⟩ := hX
  refine ⟨⟨π1 * swapLast m * π2, ?_⟩, ?_⟩
  · simp only [Equiv.Perm.mul_apply]
    rw [h2, swapLast_eq, Equiv.swap_apply_right]
    intro h
    rw [← h1] at h
    exact pm_ne_last (π1.injective h)
  · exact (VCV_eq π1 π2 h1 h2).symm

lemma algM_eq : algM d m = Submodule.span ℂ (Gset d m) := by
  apply le_antisymm
  · rw [algM, Submodule.span_le]
    rintro X ⟨τ, rfl⟩
    exact Submodule.subset_span (mem_Gset_of_ne τ.1 τ.2)
  · rw [Submodule.span_le]
    intro X hX
    obtain ⟨τ, rfl⟩ := Gset_subset X hX
    exact Submodule.subset_span ⟨τ, rfl⟩

lemma V_G_V (α β : Equiv.Perm (Fin (m + 2))) (hα : α LL = LL) (hβ : β LL = LL)
    (X : Op d (m + 2)) (hX : X ∈ Submodule.span ℂ (Gset d m)) :
    V d (m + 2) α * X * V d (m + 2) β ∈ Submodule.span ℂ (Gset d m) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π1, π2, h1, h2, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨α * π1, π2 * β, ?_, ?_, ?_⟩
    · simp [Equiv.Perm.mul_apply, h1, hα]
    · simp [Equiv.Perm.mul_apply, h2, hβ]
    · rw [V_mul, V_mul]; simp only [mul_assoc]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ a hx

lemma C_V_C_mem (π : Equiv.Perm (Fin (m + 2))) (hπ : π LL = LL) :
    Cmat d m * V d (m + 2) π * Cmat d m ∈ Submodule.span ℂ (Gset d m) := by
  by_cases hp : π (pm m) = pm m
  · have : Cmat d m * V d (m + 2) π * Cmat d m =
        (d : ℂ) • (V d (m + 2) 1 * Cmat d m * V d (m + 2) π) := by
      rw [mul_assoc, V_comm_C π hp hπ, ← mul_assoc, C_mul_C, V_one, one_mul, Matrix.smul_mul]
    rw [this]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨1, π, rfl, hπ, rfl⟩
  · set c := π (pm m) with hc
    have hc1 : c ≠ LL := by
      intro h; rw [← hπ] at h; exact pm_ne_last (π.injective h)
    set ρ := Equiv.swap c (pm m) * π with hρ
    have hρ1 : ρ (pm m) = pm m := by
      simp only [hρ, Equiv.Perm.mul_apply]; rw [← hc, Equiv.swap_apply_left]
    have hρ2 : ρ LL = LL := by
      simp only [hρ, Equiv.Perm.mul_apply]
      rw [hπ, Equiv.swap_apply_of_ne_of_ne hc1.symm (pm_ne_last (m := m)).symm]
    have hπeq : π = Equiv.swap c (pm m) * ρ := by
      rw [hρ, Equiv.swap_mul_self_mul]
    have : Cmat d m * V d (m + 2) π * Cmat d m = V d (m + 2) 1 * Cmat d m * V d (m + 2) ρ := by
      rw [hπeq, V_mul, ← mul_assoc, mul_assoc _ (V d (m + 2) ρ), V_comm_C ρ hρ1 hρ2,
        ← mul_assoc, C_V_C c hp hc1, V_one, one_mul]
    rw [this]
    exact Submodule.subset_span ⟨1, ρ, rfl, hρ2, rfl⟩

lemma G_mul_G (X Y : Op d (m + 2)) (hX : X ∈ Gset d m) (hY : Y ∈ Gset d m) :
    X * Y ∈ Submodule.span ℂ (Gset d m) := by
  obtain ⟨π1, π2, h1, h2, rfl⟩ := hX
  obtain ⟨π3, π4, h3, h4, rfl⟩ := hY
  have : V d (m + 2) π1 * Cmat d m * V d (m + 2) π2 * (V d (m + 2) π3 * Cmat d m * V d (m + 2) π4)
      = V d (m + 2) π1 * (Cmat d m * V d (m + 2) (π2 * π3) * Cmat d m) * V d (m + 2) π4 := by
    rw [V_mul]; simp only [mul_assoc]
  rw [this]
  apply V_G_V π1 π4 h1 h4
  apply C_V_C_mem
  simp [Equiv.Perm.mul_apply, h2, h3]


lemma gen_mul_G (σ : Equiv.Perm (Fin (m + 2))) (Y : Op d (m + 2)) (hY : Y ∈ Gset d m) :
    ptLast (V d (m + 2) σ) * Y ∈ Submodule.span ℂ (Gset d m) ∧
      Y * ptLast (V d (m + 2) σ) ∈ Submodule.span ℂ (Gset d m) := by
  by_cases hσ : σ LL = LL
  · rw [ptLast_V' σ hσ]
    obtain ⟨π1, π2, h1, h2, rfl⟩ := hY
    constructor
    · apply Submodule.subset_span
      refine ⟨σ * π1, π2, by simp [Equiv.Perm.mul_apply, h1, hσ], h2, ?_⟩
      rw [V_mul]; simp only [mul_assoc]
    · apply Submodule.subset_span
      refine ⟨π1, π2 * σ, h1, by simp [Equiv.Perm.mul_apply, h2, hσ], ?_⟩
      rw [V_mul]; simp only [mul_assoc]
  · have hX := mem_Gset_of_ne (d := d) σ hσ
    exact ⟨G_mul_G _ _ hX hY, G_mul_G _ _ hY hX⟩

lemma gen_mul_span (σ : Equiv.Perm (Fin (m + 2))) (Y : Op d (m + 2))
    (hY : Y ∈ Submodule.span ℂ (Gset d m)) :
    ptLast (V d (m + 2) σ) * Y ∈ Submodule.span ℂ (Gset d m) ∧
      Y * ptLast (V d (m + 2) σ) ∈ Submodule.span ℂ (Gset d m) := by
  induction hY using Submodule.span_induction with
  | mem x hx => exact gen_mul_G σ x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]; exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  | smul a x _ hx =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact ⟨Submodule.smul_mem _ a hx.1, Submodule.smul_mem _ a hx.2⟩

lemma ideal_span (X : Op d (m + 2)) (hX : X ∈ algA d m) (Y : Op d (m + 2))
    (hY : Y ∈ Submodule.span ℂ (Gset d m)) :
    X * Y ∈ Submodule.span ℂ (Gset d m) ∧ Y * X ∈ Submodule.span ℂ (Gset d m) := by
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨σ, rfl⟩ := hx; exact gen_mul_span σ Y hY
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul, mul_add]; exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  | smul a x _ hx =>
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact ⟨Submodule.smul_mem _ a hx.1, Submodule.smul_mem _ a hx.2⟩

lemma algM_le_algA : algM d m ≤ algA d m := by
  unfold algM algA
  apply Submodule.span_mono
  rintro X ⟨τ, rfl⟩
  exact ⟨τ.1, rfl⟩

lemma gen_mul_algA (σ : Equiv.Perm (Fin (m + 2))) (Y : Op d (m + 2)) (hY : Y ∈ algA d m) :
    ptLast (V d (m + 2) σ) * Y ∈ algA d m := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ', rfl⟩ := hx
    show ptLast (V d (m + 2) σ) * ptLast (V d (m + 2) σ') ∈ algA d m
    by_cases hσ : σ LL = LL
    · by_cases hσ' : σ' LL = LL
      · rw [ptLast_V' σ hσ, ptLast_V' σ' hσ', ← V_mul, ← ptLast_V' (σ * σ')]
        · exact Submodule.subset_span ⟨σ * σ', rfl⟩
        · simp [Equiv.Perm.mul_apply, hσ, hσ']
      · apply algM_le_algA
        rw [algM_eq]
        have h1 : ptLast (V d (m + 2) σ') ∈ Submodule.span ℂ (Gset d m) :=
          Submodule.subset_span (mem_Gset_of_ne σ' hσ')
        exact (ideal_span _ (Submodule.subset_span ⟨σ, rfl⟩) _ h1).1
    · apply algM_le_algA
      rw [algM_eq]
      have h1 : ptLast (V d (m + 2) σ) ∈ Submodule.span ℂ (Gset d m) :=
        Submodule.subset_span (mem_Gset_of_ne σ hσ)
      exact (ideal_span _ (Submodule.subset_span ⟨σ', rfl⟩) _ h1).2
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ a hx

lemma algA_mul (X Y : Op d (m + 2)) (hX : X ∈ algA d m) (hY : Y ∈ algA d m) :
    X * Y ∈ algA d m := by
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨σ, rfl⟩ := hx; exact gen_mul_algA σ Y hY
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ a hx

lemma V_conjTranspose {n : ℕ} (π : Equiv.Perm (Fin n)) : (V d n π)ᴴ = V d n π⁻¹ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, tensorPermutation, Matrix.of_apply]
  by_cases h : x = y ∘ π.symm
  · rw [if_pos h, if_pos]
    · simp
    · rw [h]; funext i; simp [Equiv.Perm.inv_def]
  · rw [if_neg h, if_neg]
    · simp
    · intro h'; apply h; rw [h']; funext i; simp [Equiv.Perm.inv_def]

lemma C_conjTranspose : (Cmat d m)ᴴ = Cmat d m := by
  ext x y
  simp only [Matrix.conjTranspose_apply, C_apply]
  have : Cpred y x ↔ Cpred x y := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun j a b => (h3 j a b).symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun j a b => (h3 j a b).symm⟩
  by_cases h : Cpred x y
  · rw [if_pos (this.mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]; simp

lemma algM_star (X : Op d (m + 2)) (hX : X ∈ algM d m) : Xᴴ ∈ algM d m := by
  rw [algM_eq] at hX ⊢
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π1, π2, h1, h2, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨π2⁻¹, π1⁻¹, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.inv_eq_iff_eq]; exact h2.symm
    · rw [Equiv.Perm.inv_eq_iff_eq]; exact h1.symm
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, V_conjTranspose, V_conjTranspose,
        C_conjTranspose, mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

open scoped ComplexOrder in
lemma exists_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Submodule ℂ (Matrix ι ι ℂ))
    (hmul : ∀ x ∈ B, ∀ y ∈ B, x * y ∈ B) (hstar : ∀ x ∈ B, xᴴ ∈ B) :
    ∃ e ∈ B, ∀ x ∈ B, e * x = x ∧ x * e = x := by
  let φ : B →ₗ[ℂ] Module.Dual ℂ B :=
    LinearMap.mk₂ ℂ (fun x y : B => Matrix.trace ((x : Matrix ι ι ℂ) * (y : Matrix ι ι ℂ)))
      (fun x1 x2 y => by simp [add_mul, Matrix.trace_add])
      (fun c x y => by simp [Matrix.smul_mul, Matrix.trace_smul])
      (fun x y1 y2 => by simp [mul_add, Matrix.trace_add])
      (fun c x y => by simp [Matrix.mul_smul, Matrix.trace_smul])
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h := LinearMap.congr_fun hx ⟨(x : Matrix ι ι ℂ)ᴴ, hstar _ x.2⟩
    simp only [φ, LinearMap.mk₂_apply, LinearMap.zero_apply] at h
    have := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h
    exact Subtype.ext this
  have hsurj : Function.Surjective φ := by
    rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    exact (Subspace.dual_finrank_eq).symm
  obtain ⟨e, he⟩ := hsurj ((Matrix.traceLinearMap ι ℂ ℂ).comp B.subtype)
  have htr : ∀ y ∈ B, Matrix.trace ((e : Matrix ι ι ℂ) * y) = Matrix.trace y := by
    intro y hy
    have := LinearMap.congr_fun he ⟨y, hy⟩
    simpa [φ] using this
  set E : Matrix ι ι ℂ := (e : Matrix ι ι ℂ) with hE
  have hEB : E ∈ B := e.2
  refine ⟨E, hEB, fun x hx => ⟨?_, ?_⟩⟩
  · rw [← sub_eq_zero, ← Matrix.trace_mul_conjTranspose_self_eq_zero_iff]
    have hxs := hstar x hx
    have hes := hstar _ hEB
    have h1 := htr (x * xᴴ * Eᴴ) (hmul _ (hmul _ hx _ hxs) _ hes)
    have h2 := htr (x * xᴴ) (hmul _ hx _ hxs)
    have expand : (E * x - x) * (E * x - x)ᴴ =
        E * (x * xᴴ * Eᴴ) - E * (x * xᴴ) - (x * xᴴ * Eᴴ - x * xᴴ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]; noncomm_ring
    rw [expand, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, h1, h2]
    ring
  · rw [← sub_eq_zero, ← Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
    have hxs := hstar x hx
    have hes := hstar _ hEB
    have h1 := htr (Eᴴ * xᴴ * x) (hmul _ (hmul _ hes _ hxs) _ hx)
    have h2 := htr (xᴴ * x) (hmul _ hxs _ hx)
    have expand : (x * E - x)ᴴ * (x * E - x) =
        (Eᴴ * xᴴ * x) * E - Eᴴ * xᴴ * x - ((xᴴ * x) * E - xᴴ * x) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]; noncomm_ring
    rw [expand, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm _ E,
      Matrix.trace_mul_comm _ E, h1, h2]
    ring

lemma ptLast_one' : ptLast (1 : Op d (m + 2)) = 1 := ptLast_one (k := m + 1)

end P2M_c7f17475

open P2M_c7f17475 in
theorem solution (d m : ℕ) (hd : 1 ≤ d) :
    ∃ (e : Op d (m + 2)) (S : Submodule ℂ (Op d (m + 2))),
      e ∈ algM d m ∧
      (∀ x ∈ algM d m, e * x = x ∧ x * e = x) ∧
      algM d m = corner e (algA d m) ∧
      S = corner (1 - e) (algA d m) ∧
      IsIdealOf (algM d m) (algA d m) ∧ IsIdealOf S (algA d m) ∧
      algM d m ⊓ S = ⊥ ∧ algM d m ⊔ S = algA d m ∧
      (∀ x ∈ algM d m, ∀ y ∈ S, x * y = 0 ∧ y * x = 0) := by
  have hideal : IsIdealOf (algM d m) (algA d m) := by
    refine ⟨algM_le_algA, fun x hx y hy => ?_⟩
    rw [algM_eq] at hy ⊢
    exact ideal_span x hx y hy
  have hmulM : ∀ x ∈ algM d m, ∀ y ∈ algM d m, x * y ∈ algM d m :=
    fun x _ y hy => (hideal.2 x (algM_le_algA ‹_›) y hy).1
  obtain ⟨e, heM, he⟩ := exists_unit (algM d m) hmulM algM_star
  have heA : e ∈ algA d m := algM_le_algA heM
  have hee : e * e = e := (he e heM).1
  have hcent : ∀ a ∈ algA d m, e * a = a * e := by
    intro a ha
    have h1 : e * a ∈ algM d m := (hideal.2 a ha e heM).2
    have h2 : a * e ∈ algM d m := (hideal.2 a ha e heM).1
    calc e * a = e * a * e := ((he _ h1).2).symm
      _ = e * (a * e) := mul_assoc _ _ _
      _ = a * e := (he _ h2).1
  have hone : (1 : Op d (m + 2)) ∈ algA d m := by
    have h : ptLast (tensorPermutation d (m + 2) 1) ∈ algA d m := Submodule.subset_span ⟨1, rfl⟩
    rwa [V_one, ptLast_one'] at h
  have h1e : (1 - e) ∈ algA d m := Submodule.sub_mem _ hone heA
  set S := corner (1 - e) (algA d m) with hSdef
  have hS_le : S ≤ algA d m := by
    rw [hSdef, corner, Submodule.span_le]
    rintro x ⟨a, ha, rfl⟩
    exact algA_mul _ _ (algA_mul _ _ h1e ha) h1e
  have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  have he2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
  have hSe : ∀ y ∈ S, e * y = 0 ∧ y * e = 0 := by
    intro y hy
    rw [hSdef, corner] at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, _, rfl⟩ := hx
      constructor
      · rw [← mul_assoc, ← mul_assoc, he1, zero_mul, zero_mul]
      · rw [mul_assoc, he2, mul_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx.1, hy.1, hx.2, hy.2]; simp
    | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx.1, hx.2]; simp
  refine ⟨e, S, heM, he, ?_, rfl, hideal, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx
      apply Submodule.subset_span
      refine ⟨x, algM_le_algA hx, ?_⟩
      rw [(he x hx).1, (he x hx).2]
    · rw [corner, Submodule.span_le]
      rintro x ⟨a, ha, rfl⟩
      exact hmulM _ (hideal.2 a ha e heM).2 _ heM
  · refine ⟨hS_le, fun x hx y hy => ?_⟩
    have hxc : x * (1 - e) = (1 - e) * x := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hcent x hx]
    rw [hSdef, corner] at hy ⊢
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      constructor
      · apply Submodule.subset_span
        refine ⟨x * a, algA_mul _ _ hx ha, ?_⟩
        rw [← mul_assoc, ← mul_assoc, hxc, mul_assoc (1 - e) x a]
      · apply Submodule.subset_span
        refine ⟨a * x, algA_mul _ _ ha hx, ?_⟩
        rw [mul_assoc, ← hxc, ← mul_assoc, ← mul_assoc, mul_assoc (1 - e) a x]
    | zero => simp
    | add z w _ _ hz hw =>
      rw [mul_add, add_mul]; exact ⟨Submodule.add_mem _ hz.1 hw.1, Submodule.add_mem _ hz.2 hw.2⟩
    | smul c z _ hz =>
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact ⟨Submodule.smul_mem _ c hz.1, Submodule.smul_mem _ c hz.2⟩
  · rw [Submodule.eq_bot_iff]
    rintro x ⟨hxM, hxS⟩
    rw [← (he x hxM).1]
    exact (hSe x hxS).1
  · apply le_antisymm (sup_le algM_le_algA hS_le)
    intro a ha
    rw [Submodule.mem_sup]
    have hae : a * e = e * a := (hcent a ha).symm
    refine ⟨e * a * e, hmulM _ (hideal.2 a ha e heM).2 _ heM, (1 - e) * a * (1 - e),
      Submodule.subset_span ⟨a, ha, rfl⟩, ?_⟩
    have h1 : e * a * e = e * a := by rw [mul_assoc, hae, ← mul_assoc, hee]
    have h2 : (1 - e) * a * (1 - e) = a - e * a - a * e + e * a * e := by noncomm_ring
    rw [h2, h1, hae]
    abel
  · intro x hx y hy
    constructor
    · rw [← (he x hx).2, mul_assoc, (hSe y hy).1, mul_zero]
    · rw [← (he x hx).1, ← mul_assoc, (hSe y hy).2, zero_mul]
