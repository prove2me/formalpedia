-- Prove2me | solution 1 for Young.Hybrid.shiftH_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:16:00.037074+00:00
-- url     : https://prove2.me/submissions/e29abd28-f5d0-443d-babc-2e8a3810cca6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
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
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_22.hex_b4.Thm_Young_Hybrid_charPart_delta_eq
import Mathlib

/-!
# `S_{≤Y}` = residue term + shifted integral (blueprint, Prop. 5.3)

* `smoothSumSmall_split`: `S_{≤Y} = smallPart (main) + smallPart (shift)`, where `smallPart F`
  is the regrouped sum with `F r c g` in place of the evaluated moduli sum. The main term is
  the residue `w̃(1) (Q/rc) P(1) ν_c(1) δ_{kg}^{(c)}(1)`; the shift term is
  `(1/2π) ∫ w̃(ε+iy) (Q/rc)^{ε+iy} Z_{c,kg}(ε+iy) dy`.
* `integrable_phiLine`: `Φ(y) = w̃(ε+iy) ζ(ε+iy) P(ε+iy)` is integrable on `ℝ` for `0 < ε < 1`.
* `smallShift_eq`: the shift term is `(1/2π) ∫ Φ(y) H(y) dy`, where `H(y)` is a finite sum in
  which every factor other than `Φ` is bounded on the line.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid







































open scoped Classical in
open Complex in
theorem shiftH_term_eq (w : YWeight) {Q T N Y ε : ℝ} {k : ℕ} (hk : k ≠ 0) (hε : 0 < ε)
    (α : ℕ × ℕ → ℂ) (y : ℝ) (x : Σ j : ℕ, DirichletCharacter ℂ j) (r : ℕ) {u v : ℕ × ℕ}
    (hu : u ∈ pairs N) (hv : v ∈ pairs N) :
    (if smallCond Y k r x u v then
      ((r * k : ℕ) : ℂ) * charPart α x u v *
        ((x.1 : ℂ) / (x.1.totient : ℂ) * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y)
    else 0) * wHat w T (logRatio u v) =
      ∑ S ∈ (primeBox k N).powerset, sepTerm w Q T N Y ε k α y x r S u v := by
  have hs : 0 < ((ε : ℂ) + y * I).re := by simpa using hε
  have key := charPart_delta_eq α hk hu hv x hs
  unfold smallCond lineB sepTerm kappa
  by_cases h1 : ((x.1 * r : ℕ) : ℝ) ≤ Y
  swap
  · have h1' : ¬ (x.1 : ℝ) * r ≤ Y := by push_cast at h1; exact h1
    simp [h1']
  by_cases h2 : orthCond (r * k) u v
  swap
  · simp [h2]
  by_cases h4 : ∀ p, p.Prime → p ∣ r → p ∣ k
  swap
  · simp [h4]
  simp only [if_pos h4, h1, h2, true_and, ↓reduceIte]
  generalize hX : ((Q / (r * x.1) : ℝ) : ℂ) ^ ((ε : ℂ) + y * I) = X
  generalize hν : nuFac x.1 (ε + y * I) = ν
  generalize hδ : deltaFac x.1 (k * (u.1 * u.2 * v.1 * v.2)) (ε + y * I) = δ
  generalize hW : wHat w T (logRatio u v) = W
  rw [hδ] at key
  have e1 : (if Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
      ((r * k : ℕ) : ℂ) * charPart α x u v * ((x.1 : ℂ) / (x.1.totient : ℂ) * (X * ν * δ))
      else 0) * W = ((r * k : ℕ) : ℂ) * ((x.1 : ℂ) / (x.1.totient : ℂ)) * X * ν * W *
        (if Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) then charPart α x u v * δ else 0) := by
    by_cases h3 : Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2))
    · rw [if_pos ⟨h3, h4⟩, if_pos h3]; ring
    · rw [if_neg (fun h ↦ h3 h.1), if_neg h3]; ring
  rw [e1, key]
  by_cases hck : Nat.Coprime x.1 k
  · rw [if_pos hck, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [if_pos hck]
    ring
  · rw [if_neg hck]
    simp [hck]



end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The separated `H(y)`**: `H(y) = Σ_r Σ_S a_{r,S}(y) Σ_χ κ_r(c) B_{r,S}(χ)`, with
`a_{r,S} = 1[r k-smooth] rk ∏_S f_p` and `B_{r,S}(χ)` the bilinear form `sepForm`. -/
theorem solution (w : YWeight) {Q T N Y ε : ℝ} {k : ℕ} (hk : k ≠ 0) (hε : 0 < ε)
    (α : ℕ × ℕ → ℂ) (y : ℝ) :
    shiftH w Q T N Y ε k α y =
      ∑ r ∈ moduliW Q, ∑ S ∈ (primeBox k N).powerset,
        ((if ∀ p, p.Prime → p ∣ r → p ∣ k then ((r * k : ℕ) : ℂ) else 0) *
          ∏ p ∈ S, sepF (ε + y * Complex.I) p) *
        ∑ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x := by
  unfold shiftH
  have h1 : ∀ x ∈ allPrim ⌊2 * Q⌋₊, ∀ r ∈ moduliW Q,
      (∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if smallCond Y k r x u v then
          ((r * k : ℕ) : ℂ) * charPart α x u v *
            ((x.1 : ℂ) / (x.1.totient : ℂ) * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y)
        else 0) * wHat w T (logRatio u v)) =
      ∑ S ∈ (primeBox k N).powerset, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        sepTerm w Q T N Y ε k α y x r S u v := by
    intro x _ r _
    rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ shiftH_term_eq w hk hε α y x r hu hv,
      sum_congr rfl fun u _ ↦ sum_comm]
    exact sum_comm
  rw [sum_congr rfl fun x hx ↦ sum_congr rfl fun r hr ↦ h1 x hx r hr, sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold sepForm sepTerm
  simp only [mul_sum]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  ring
