-- Prove2me | solution 1 for NullConeClock.radial_pair_bound_from_regular_weyl_focusing_budget
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T07:21:44.929941+00:00
-- url     : https://prove2.me/submissions/a351e39e-dad7-41e6-ad1a-24e114c7d178

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_34.hex_11.Thm_NullConeClock_radial_weyl_focusing_diverges
import Theorems.hex_48.hex_1c.Thm_XerothNullConeChecks_radial_pair_log_bound_under_quadratic_budget

open Real intervalIntegral Finset Filter
open scoped Topology

theorem solution {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε L ℏ κ : ℝ)
    (hε : 0 < ε) (hL : ε < L) (hℏ : 0 < ℏ) (hκ : 0 < κ) (ψ : H) (hψ : ψ ≠ 0)
    (x y : (N : ℕ) → Fin N → E) (T : E → H) (Tsub : ∀ u v, T (u-v) = T u-T v)
    (Tsmul : ∀ (r : ℝ) u, T (r • u) = (r : ℂ) • T u) (Q : ℕ → ℝ)
    (s : ℕ → ℝ) (D : ℝ) (hD : 0 < D)
    (hScale : ∀ᶠ N in atTop, 0 < s N)
    (hbudget : ∀ᶠ N in atTop, Q N ≤ D * s N) :
    let u := fun x : ℝ => Real.sin (Real.pi*x)^2 * Real.sin (2*Real.pi*x)
    let v := fun x : ℝ => Real.sin (Real.pi*x)^2 * (Real.cos (2*Real.pi*x)+1/2)
    let l := fun N : ℕ => (L-ε)/(N:ℝ)
    let o := fun N (i : ℕ) => ε+(i:ℝ)*l N
    let τ := fun N i z => (z-o N i)/l N
    let gram := fun N i (p q : ℝ → ℝ) => ∫ z in o N i..(o N i+l N), z^3*(p (τ N i z)*q (τ N i z))
    let f := fun N i z => z*u (τ N i z)
    let g := fun N i z => z*v (τ N i z)
    let br := fun N i => (1/(2*κ)) * ∫ z in o N i..(o N i+l N),
      deriv (f N i) z*g N i z + u (τ N i z)*(∫ j in o N i..z, v (τ N i j))
    (∀ (N : ℕ) (i : Fin N), ‖x N i‖^2 = gram N i u u ∧ inner ℝ (x N i) (y N i) = gram N i u v ∧
        ‖y N i‖^2 = gram N i v v ∧ 2*(inner ℂ (T (x N i)) (T (y N i))).im = ℏ*br N i*‖ψ‖^2) →
    (∀ (N : ℕ) (i j : Fin N), i ≠ j → inner ℝ (x N i) (x N j) = 0 ∧ inner ℝ (x N i) (y N j) = 0 ∧
        inner ℝ (y N i) (x N j) = 0 ∧ inner ℝ (y N i) (y N j) = 0) →
    (∀ (N : ℕ) (z : Fin N × Bool → E), Orthonormal ℝ z →
        (∑ i : Fin N, (‖T (z (i,false))‖^2 + ‖T (z (i,true))‖^2)/4) ≤ Q N) →
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^2 ≤ A * s N ∧
      (∑ k ∈ Finset.Icc 1 N, ((s N) / 2) * Real.sin (2 * (k : ℝ) / s N) / (k : ℝ)^2)
        ≤ 1 + (Real.log A + Real.log (s N)) / 2 := by
  dsimp only
  intro hgrams horth hform
  have hraw := NullConeClock.radial_weyl_focusing_diverges ε L ℏ κ hε hL hℏ hκ ψ hψ x y
    T Tsub Tsmul Q
  dsimp only at hraw
  obtain ⟨⟨C,hC,hlower⟩,_⟩ := hraw hgrams horth hform
  let d := L - ε
  let ℓ := fun N : ℕ => d / (N : ℝ)
  let K := ‖ψ‖^2 * ((Real.pi / Real.sqrt 10) * (ℏ / κ)) * Real.log (L / ε)
  have hd : 0 < d := sub_pos.mpr hL
  have hlog : 0 < Real.log (L / ε) := Real.log_pos ((one_lt_div₀ hε).2 hL)
  have hK : 0 < K := by dsimp [K]; positivity
  let A := (D * (8*d^2)) / K
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  have hℓ : Tendsto ℓ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he2 : 0 < ε/(2*C) := by positivity
  filter_upwards [hlower, hScale, hbudget, eventually_gt_atTop (0 : ℕ),
    hℓ.eventually (eventually_lt_nhds he2), hℓ.eventually (eventually_lt_nhds hε)]
    with N hlow hS hQ hN hsmall1 hsmall2
  let lN := ℓ N
  have hNc : 0 < (N:ℝ) := by exact_mod_cast hN
  have hl : 0 < lN := div_pos hd hNc
  have hsmall : C * (lN / ε) ≤ 1/2 := by
    change lN < ε / (2*C) at hsmall1
    have h := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hsmall1
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hε).mpr
    nlinarith only [h]
  have hden1 : 0 < 1 + C * (lN / ε) := by positivity
  have hfrac : (1/4:ℝ) ≤ (1-C*(lN/ε))/(1+C*(lN/ε)) := by
    apply (le_div_iff₀ hden1).2
    linarith only [hsmall]
  have hsmall' : lN/(2*ε) ≤ 1 := by
    change lN < ε at hsmall2
    apply (div_le_iff₀ (by positivity : 0 < 2*ε)).2
    linarith only [hsmall2,hε]
  have hden : 0 < (1+lN/(2*ε))*lN^2 := by positivity
  have hsubden : (1+lN/(2*ε))*lN^2 ≤ 2*lN^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hsmall']) (sq_nonneg _)
  have hnumerator :
      K / 4 ≤ ‖ψ‖^2 * ((Real.pi/Real.sqrt 10)*(ℏ/κ)) *
        ((1-C*(lN/ε))/(1+C*(lN/ε))) * Real.log (L/ε) := by
    calc
      K / 4 = K * (1/4) := by ring
      _ ≤ K * ((1-C*(lN/ε))/(1+C*(lN/ε))) :=
        mul_le_mul_of_nonneg_left hfrac hK.le
      _ = _ := by dsimp [K]; ring
  change ‖ψ‖^2 * ((Real.pi/Real.sqrt 10)*(ℏ/κ)) *
      ((1-C*(lN/ε))/(1+C*(lN/ε))) * Real.log (L/ε) /
      ((1+lN/(2*ε))*lN^2) ≤ Q N at hlow
  have hlow' := hnumerator.trans ((div_le_iff₀ hden).mp hlow)
  have hQnonneg : 0 ≤ Q N := by
    apply nonneg_of_mul_nonneg_left _ hden
    exact (by positivity : 0 ≤ K/4).trans hlow'
  have comb : K/4 ≤ D*s N*(2*lN^2) :=
    (hlow'.trans (mul_le_mul_of_nonneg_left hsubden hQnonneg)).trans
      (mul_le_mul_of_nonneg_right hQ (by positivity))
  have hprod := mul_le_mul_of_nonneg_right comb (sq_nonneg (N:ℝ))
  have heq : (D*s N*(2*lN^2))*(N:ℝ)^2 = D*s N*(2*d^2) := by
    dsimp only [lN,ℓ]
    field_simp <;> ring
  rw [heq] at hprod
  have hNsquare : (N:ℝ)^2 ≤ A*s N := by
    unfold A
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hK).2
    nlinarith only [hprod]
  exact ⟨hNsquare,
    XerothNullConeChecks.radial_pair_log_bound_under_quadratic_budget N (s N) A hN hS hNsquare⟩
