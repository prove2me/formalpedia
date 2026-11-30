-- Prove2me | solution 1 for Auto.selected_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:53:34.928931+00:00
-- url     : https://prove2.me/submissions/fea462c0-48e8-4909-a7d0-bb29476978c1

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{B : Type*} [SeminormedAddCommGroup B]
    {J k : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ)
    (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    {r0 D : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0))
    (e : Fin k → Fin J) (hk : 0 < k)
    (hgap : ∀ i j, i < j → (e i).val + 1 < (e j).val) :
    (∑ i, ‖a (N (e i).succ) - a (N (e i).castSucc)‖ ^ (2 : ℕ)) ≤
      D * ((k * 2 : ℕ) : ℝ) ^ (1 - 2 / r0) := by
  classical
  -- the interleaved chain  N (e 0) < N (e 0 + 1) < N (e 1) < N (e 1 + 1) < ...
  have hL : 2 * k - 1 + 1 = 2 * k := by omega
  let idx : Fin (2 * k - 1 + 1) → Fin k := fun i => ⟨i.val / 2, by have := i.isLt; omega⟩
  let M : Fin (2 * k - 1 + 1) → ℕ := fun i =>
    if i.val % 2 = 0 then N (e (idx i)).castSucc else N (e (idx i)).succ
  have hM : StrictMono M := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    simp only [M, idx, Fin.coe_castSucc, Fin.val_succ]
    by_cases hp : i.val % 2 = 0
    · have h1 : (i.val + 1) % 2 ≠ 0 := by omega
      have h2 : (i.val + 1) / 2 = i.val / 2 := by omega
      rw [if_pos hp, if_neg h1]
      have : (⟨(i.val + 1) / 2, by omega⟩ : Fin k) = ⟨i.val / 2, by omega⟩ := Fin.ext h2
      rw [this]
      exact hN Fin.castSucc_lt_succ
    · have h1 : (i.val + 1) % 2 = 0 := by omega
      have h2 : (i.val + 1) / 2 = i.val / 2 + 1 := by omega
      rw [if_neg hp, if_pos h1]
      apply hN
      rw [Fin.lt_def]
      simp only [Fin.val_succ, Fin.val_castSucc]
      exact hgap _ _ (by rw [Fin.lt_def]; simp only; omega)
  have hMpos : ∀ q, 0 < M q := by
    intro q; simp only [M]; split_ifs <;> exact hNpos _
  have hjk := hjump (2 * k - 1) (by omega) M hM hMpos
  -- the selected jumps are the even-indexed jumps of the chain
  let φ : Fin k → Fin (2 * k - 1) := fun t => ⟨2 * t.val, by have := t.isLt; omega⟩
  have hφ : Function.Injective φ := by
    intro s t h; simp only [φ, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hterm : ∀ t : Fin k, ‖a (N (e t).succ) - a (N (e t).castSucc)‖ ^ (2 : ℕ) =
      ‖a (M (φ t).succ) - a (M (φ t).castSucc)‖ ^ (2 : ℕ) := by
    intro t
    have hidx1 : idx (φ t).succ = t := Fin.ext (by simp [idx, φ] <;> omega)
    have hidx0 : idx (φ t).castSucc = t := Fin.ext (by simp [idx, φ])
    simp only [M]
    rw [if_neg (by simp [φ] <;> omega), if_pos (by simp [φ]), hidx1, hidx0]
  calc (∑ i, ‖a (N (e i).succ) - a (N (e i).castSucc)‖ ^ (2 : ℕ))
      = ∑ t, ‖a (M (φ t).succ) - a (M (φ t).castSucc)‖ ^ (2 : ℕ) := Finset.sum_congr rfl (fun t _ => hterm t)
    _ = ∑ q ∈ Finset.univ.image φ, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ) := by
        rw [Finset.sum_image (fun s _ t _ h => hφ h)]
    _ ≤ ∑ q : Fin (2 * k - 1), ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ D * ((2 * k - 1 : ℕ) : ℝ) ^ (1 - 2 / r0) := hjk
    _ ≤ D * ((k * 2 : ℕ) : ℝ) ^ (1 - 2 / r0) := by
        apply mul_le_mul_of_nonneg_left _ hD
        apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : 2 * k - 1 ≤ k * 2))
        have : 2 / r0 ≤ 1 := by rw [div_le_one (by linarith)]; exact hr0
        linarith
