-- Prove2me | solution 1 for Young.Hybrid.RD_term_sep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:22:30.2563+00:00
-- url     : https://prove2.me/submissions/aad7ae5d-c4ef-4f28-825f-d5f650da5873

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_22.hex_b4.Thm_Young_Hybrid_charPart_delta_eq
import Theorems.hex_cf.hex_55.Thm_Young_Hybrid_indC_eq_orth
import Theorems.hex_db.hex_0c.Thm_Young_Hybrid_twist_mul_eq_zero
import Mathlib

set_option maxHeartbeats 1600000

/-!
# The error sum `𝒟` as separated bilinear forms (blueprint, Section 5.5)

For fixed `g`, the bilinear form `Σ_{u,v} A_u \bar A_v R_𝒟(g; u₁v₂, v₁u₂)` is expanded into
pieces indexed by `(d, r₀, S, χ)`: Möbius over `d ∣ g`, the `(kg)`-smooth `r₀`, the separation
subsets `S` of `δ_{kg u₁u₂v₁v₂}(1)`, and the primitive characters `χ`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

























end Young.Hybrid



set_option maxHeartbeats 1600000
open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **One `(u, v)` term of the `𝒟` form, separated.** -/
theorem solution (w : YWeight) {T Y N : ℝ} {k B g : ℕ} (hk : k ≠ 0) (hg : g ≠ 0)
    (A : ℕ × ℕ → ℂ) {u v : ℕ × ℕ} (hu : u ∈ pairs N) (hv : v ∈ pairs N) :
    A u * conj (A v) * RD w T Y k B g (u.1 * v.2) (v.1 * u.2) =
      ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ S ∈ (primeBox (k * g) N).powerset, ∑ x ∈ allPrim B,
        (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          kapD Y k g d r x.1 *
          (if orthCond (d * k * r) u v then
            twist (sepCoeff A (k * g) S 1) x u * conj (twist (sepCoeff' A (k * g) S 1) x v) *
              wHat w T (logRatio u v) else 0) := by
  have hkg : k * g ≠ 0 := mul_ne_zero hk hg
  -- one `(d, r, x)` term
  have key : ∀ d r : ℕ, ∀ x : Σ j : ℕ, DirichletCharacter ℂ j,
      A u * conj (A v) * wHat w T (logRatio u v) * ((μ d : ℂ) *
        (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧
            Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) then
          indC (u.1 * v.2) (v.1 * u.2) (d * k * r) * (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
            kap0 x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) * hDw Y g d r x.1
        else 0)) =
      ∑ S ∈ (primeBox (k * g) N).powerset,
        (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          kapD Y k g d r x.1 *
          (if orthCond (d * k * r) u v then
            twist (sepCoeff A (k * g) S 1) x u * conj (twist (sepCoeff' A (k * g) S 1) x v) *
              wHat w T (logRatio u v) else 0) := by
    intro d r x
    have hK : k * g * ((u.1 * v.2) * (v.1 * u.2)) = k * g * (u.1 * u.2 * v.1 * v.2) := by ring
    have hsep := charPart_delta_eq A hkg hu hv x (s := 1) (by norm_num)
    by_cases hsm : ∀ p, p.Prime → p ∣ r → p ∣ k * g
    swap
    · rw [if_neg (fun h ↦ hsm h.1), mul_zero, mul_zero]
      symm
      refine sum_eq_zero fun S _ ↦ ?_
      rw [if_neg hsm]; ring
    rw [hK]
    have hchar : x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ)) * (A u * conj (A v)) =
        charPart A x u v := by
      unfold charPart
      push_cast
      simp only [map_mul, Complex.conj_conj]
      ring
    by_cases hc : Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2))
    · have hkc : Nat.Coprime x.1 (k * g) := Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hc
      rw [if_pos (And.intro hsm hc)]
      rw [if_pos hc, if_pos hkc] at hsep
      unfold kapD kap0
      simp only [if_pos hkc, if_pos hsm]
      rw [indC_eq_orth]
      have e : A u * conj (A v) * wHat w T (logRatio u v) * ((μ d : ℂ) *
          ((if orthCond (d * k * r) u v then (1 : ℂ) else 0) *
            (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
            ((x.1.totient : ℂ)⁻¹ * (nuFac x.1 1 * deltaFac x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) 1)) *
            hDw Y g d r x.1)) =
          (μ d : ℂ) * (if orthCond (d * k * r) u v then (1 : ℂ) else 0) * wHat w T (logRatio u v) *
            ((x.1.totient : ℂ)⁻¹ * nuFac x.1 1 * hDw Y g d r x.1) *
            (charPart A x u v * deltaFac x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) 1) := by
        rw [← hchar]; ring
      rw [e, hsep, mul_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> ring
    · have hz : ∀ S, twist (sepCoeff A (k * g) S 1) x u *
          conj (twist (sepCoeff' A (k * g) S 1) x v) = 0 ∨ ¬ Nat.Coprime x.1 (k * g) := by
        intro S
        by_cases hkc : Nat.Coprime x.1 (k * g)
        · left
          refine twist_mul_eq_zero _ _ x fun h ↦ hc ?_
          have : k * g * (u.1 * u.2 * v.1 * v.2) = (k * g) * (u.1 * u.2 * v.1 * v.2) := rfl
          exact Nat.Coprime.mul_right hkc h
        · right; exact hkc
      rw [if_neg (fun h ↦ hc h.2), mul_zero, mul_zero]
      symm
      refine sum_eq_zero fun S _ ↦ ?_
      unfold kapD
      rcases hz S with h | h
      · split_ifs <;> simp [h]
      · rw [if_neg h]; ring
  unfold RD wGen
  rw [show Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ) = logRatio u v from rfl]
  conv_lhs => simp only [Finset.mul_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm (s := (primeBox (k * g) N).powerset)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← key d r x]
  ring
