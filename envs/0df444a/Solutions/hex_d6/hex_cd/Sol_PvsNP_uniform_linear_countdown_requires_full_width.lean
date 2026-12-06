-- Prove2me | solution 1 for PvsNP.uniform_linear_countdown_requires_full_width
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:31:32.654769+00:00
-- url     : https://prove2.me/submissions/217493e0-1bfe-4b35-9aa4-9fd5893e8f6f

import Mathlib

set_option autoImplicit false

namespace PvsNP.LinearTreeContexts

/-- Time probes that read a named input uniquely force independent
vectors in any common linear representation. -/
theorem finrank_of_point_probes {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (sample : Fin n → V) (probe : Fin n → V →ₗ[K] K)
    (separates : ∀ i j, probe i (sample j) = if i = j then 1 else 0) :
    n ≤ Module.finrank K V := by
  let all := LinearMap.pi probe
  have pointVectors : (⇑all ∘ sample) = fun i => Pi.single i (1 : K) := by
    funext i j
    simp only [Function.comp_apply, all, LinearMap.pi_apply, separates, Pi.single_apply]
  have independent : LinearIndependent K sample :=
    LinearIndependent.of_comp all (pointVectors ▸ Pi.linearIndependent_single_one (Fin n) K)
  simpa using independent.fintype_card_le_finrank

/-- For one common countdown model, collecting zero tests at successive
times and taking successive differences recovers a full basis. -/
theorem countdown_zero_probe_requires_full_width {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (n : ℕ) (encode : ℕ → V)
    (advance : V →ₗ[K] V) (observe : V →ₗ[K] K)
    (stepExact : ∀ x < n, advance (encode x) = encode (x - 1))
    (zeroExact : ∀ x < n, observe (encode x) = if x = 0 then 1 else 0) :
    n ≤ Module.finrank K V := by
  have iterate (i x : ℕ) (bound : x < n) : (advance ^ i) (encode x) = encode (x - i) := by
    induction i with
    | zero => simp
    | succ i ih =>
        rw [pow_succ', Module.End.mul_apply, ih, stepExact _ (by omega)]
        congr 1
  let timed (i : ℕ) := observe.comp (advance ^ i)
  have timedValue (i : ℕ) (j : Fin n) : timed i (encode j.val) = if j.val ≤ i then 1 else 0 := by
    change observe ((advance ^ i) (encode j.val)) = _
    rw [iterate _ _ j.isLt, zeroExact _ (by omega)]
    simp only [Nat.sub_eq_zero_iff_le]
  let probe (i : Fin n) :=
    if i.val = 0 then timed 0 else timed i.val - timed (i.val - 1)
  apply finrank_of_point_probes (fun j => encode j.val) probe
  intro i j
  have equalValue : i = j ↔ i.val = j.val := ⟨congrArg Fin.val, Fin.ext⟩
  by_cases iz : i.val = 0
  · simp only [probe, iz, ↓reduceIte, timedValue, Nat.le_zero, equalValue, eq_comm]
  · simp only [probe, iz, ↓reduceIte, LinearMap.sub_apply, timedValue, equalValue]
    by_cases previous : j.val ≤ i.val - 1
    · have current : j.val ≤ i.val := by omega
      have different : i.val ≠ j.val := by omega
      simp [current, previous, different]
    · by_cases current : j.val ≤ i.val
      · have same : i.val = j.val := by omega
        have positive : 0 < j.val := by omega
        simp [same, positive]
      · have different : i.val ≠ j.val := by omega
        simp [current, previous, different]

end PvsNP.LinearTreeContexts

theorem solution {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (n : ℕ) (encode : ℕ → V)
    (advance : V →ₗ[K] V) (observe : V →ₗ[K] K)
    (stepExact : ∀ x < n, advance (encode x) = encode (x - 1))
    (zeroExact : ∀ x < n, observe (encode x) = if x = 0 then 1 else 0) :
    n ≤ Module.finrank K V := by
  exact PvsNP.LinearTreeContexts.countdown_zero_probe_requires_full_width
    n encode advance observe stepExact zeroExact
