-- Prove2me | solution 1 for Young.Hybrid.sum_norm_sq_lam1
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:38.160578+00:00
-- url     : https://prove2.me/submissions/27f2c608-44f5-43a9-a222-14980aa670f5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_77.hex_c7.Thm_Young_Hybrid_char_natCast_eq_zero
import Theorems.hex_0d.hex_7b.Thm_Young_Hybrid_lam1_mul_conj
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Mathlib

/-!
# Orthogonality and the diagonal (first steps of Young's Proposition 5.5)

* `sum_char_mul_conj`: `∑_{ψ mod m} ψ(u) \bar ψ(v) = φ(m) 1[(v, m) = 1, u ≡ v (mod m)]`.
* `sum_norm_sq_lam1`: expanding `∑_{ψ mod m} |∑ α_{a,b} λ_{ψ,t}(a, b)|²` by orthogonality, which
  leaves the pairs with `a₁b₂ ≡ a₂b₁ (mod m)`, weighted by `(a₁b₂/(a₂b₁))^{it}`.
* `eq_of_mul_eq`: on coprime pairs, `a₁b₂ = a₂b₁` forces `(a₁, b₁) = (a₂, b₂)`, so the diagonal
  `a₁b₂ = a₂b₁` of Young's (5.26) is exactly `x = y`.
* `sum_norm_sq_lam1_diag`: the diagonal part is `φ(m) ∑_{(ab, m) = 1} |α_{a,b}|²`.
-/

open Finset

namespace Young.Hybrid

theorem conj_char_eq_inv {m : ℕ} (ψ : DirichletCharacter ℂ m) {v : ZMod m} (hv : IsUnit v) :
    (starRingEnd ℂ) (ψ v) = ψ v⁻¹ := by
  have h1 : ψ v * ψ v⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hv, map_one]
  have h2 : ψ v * (starRingEnd ℂ) (ψ v) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    obtain ⟨u, rfl⟩ := hv
    rw [ψ.unit_norm_eq_one u]; norm_num
  have h0 : ψ v ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ h0 (h2.trans h1.symm)

/-- **Orthogonality**: `∑_{ψ mod m} ψ(u) \bar{ψ(v)} = φ(m)` if `(v, m) = 1` and `u ≡ v (mod m)`,
and `0` otherwise. -/
theorem sum_char_mul_conj {m : ℕ} [NeZero m] (u v : ℕ) :
    ∑ ψ : DirichletCharacter ℂ m, ψ u * (starRingEnd ℂ) (ψ v) =
      if Nat.Coprime v m ∧ (u : ZMod m) = v then (m.totient : ℂ) else 0 := by
  by_cases hv : Nat.Coprime v m
  · have hu : IsUnit (v : ZMod m) := (ZMod.isUnit_iff_coprime v m).2 hv
    have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (u : ZMod m)
    have e : ∑ ψ : DirichletCharacter ℂ m, ψ u * (starRingEnd ℂ) (ψ v) =
        ∑ ψ : DirichletCharacter ℂ m, ψ (v : ZMod m)⁻¹ * ψ (u : ZMod m) :=
      sum_congr rfl fun ψ _ ↦ by rw [conj_char_eq_inv ψ hu, mul_comm]
    rw [e, this]
    exact if_congr ⟨fun h ↦ ⟨hv, h.symm⟩, fun h ↦ h.2.symm⟩ rfl rfl
  · have h0 : ∀ ψ : DirichletCharacter ℂ m, ψ v = 0 := fun ψ ↦ char_natCast_eq_zero ψ hv
    simp [h0, hv]











end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- **Expanding by orthogonality**:
`∑_{ψ mod m} |∑ α λ_{ψ,t}|² = φ(m) ∑_{x, y} 1[(a₂b₁, m) = 1, a₁b₂ ≡ a₂b₁] α_x \bar α_y
(a₁b₂/(a₂b₁))^{it}`. -/
theorem solution {m : ℕ} [NeZero m] (N t : ℝ) (α : ℕ × ℕ → ℂ) :
    ((∑ ψ : DirichletCharacter ℂ m, ‖∑ x ∈ pairs N, α x * lam1 ψ t x‖ ^ 2 : ℝ) : ℂ) =
      (m.totient : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if Nat.Coprime (y.1 * x.2) m ∧ ((x.1 * y.2 : ℕ) : ZMod m) = (y.1 * x.2 : ℕ) then
          α x * (starRingEnd ℂ) (α y) *
            Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
              Complex.I)
        else 0 := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, map_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  have e : ∀ ψ : DirichletCharacter ℂ m,
      α x * lam1 ψ t x * ((starRingEnd ℂ) (α y) * (starRingEnd ℂ) (lam1 ψ t y)) =
        (α x * (starRingEnd ℂ) (α y) *
          Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
            Complex.I)) * (ψ (x.1 * y.2 : ℕ) * (starRingEnd ℂ) (ψ (y.1 * x.2 : ℕ))) := by
    intro ψ
    have := lam1_mul_conj ψ t hx1 hx2 hy1 hy2
    calc α x * lam1 ψ t x * ((starRingEnd ℂ) (α y) * (starRingEnd ℂ) (lam1 ψ t y))
        = α x * (starRingEnd ℂ) (α y) * (lam1 ψ t x * (starRingEnd ℂ) (lam1 ψ t y)) := by ring
      _ = _ := by rw [this]; ring
  simp_rw [e]
  rw [← mul_sum]
  rw [sum_char_mul_conj (m := m) (x.1 * y.2) (y.1 * x.2)]
  split_ifs <;> ring
