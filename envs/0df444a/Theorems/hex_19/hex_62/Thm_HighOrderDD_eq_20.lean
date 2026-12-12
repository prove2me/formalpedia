-- Prove2me | Theorems.hex_19.hex_62.Thm_HighOrderDD_eq_20
-- name    : HighOrderDD.eq_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:55.304948+00:00
-- url     : https://prove2.me/theorems/1962ffcf-e5f6-5710-8e7a-8e37c2da08b5
-- title:
--   Eq. (20) (first Magnus term $\|\Omega_1(T)\|\le 2^Ke^{2T}JT^{K+1}/(K+1)!$ under order-$K$ moment cancellation)
-- statement:
--   Let $A$ be a complex Banach algebra (e.g. the bounded operators on $\mathbb C^{2^n}\otimes\mathcal H_B$), $H_0\in A$ with $\|H_0\|\le1$, and $\widehat H:[0,1]\to A$ (strongly) measurable with $\|\widehat H(\tau)\|\le J$ satisfying the order-$K$ moment conditions (Eq. (14))
--   $$\int_0^1\tau^m\widehat H(\tau)\,d\tau=0,\qquad m=0,\dots,K-1.$$
--   Then for every $T>0$ the first Magnus term $\Omega_1(T)=-i\int_0^T e^{iH_0t}\widehat H(t/T)e^{-iH_0t}\,dt$ (Eqs. (15)-(16)) satisfies
--   $$\|\Omega_1(T)\|\le\frac{2^Ke^{2T}}{(K+1)!}\,J\,T^{K+1}.$$
--
--   Differences from the source:
--   - generalization: bounded operators on ℂ^{2^n} ⊗ H_B → any complex Banach algebra A; reason: B(ℂ^{2^n} ⊗ H_B) is a complex Banach algebra; the argument (16)-(19) uses only the norm and exp
--   - generalization: ‖H_0‖ = 1, H_0 = H_S ⊗ I_B + I_S ⊗ H_B Hermitian → H_0 ∈ A with ‖H_0‖ ≤ 1; reason: the paper H_0 is an instance; the bound ‖L‖ ≤ 2 in (18) needs only ‖H_0‖ ≤ 1
--   - generalization: Ĥ(τ) = Σ_α y_α(τ) σ_α ⊗ B_α with ‖Ĥ(τ)‖ = J (Eqs. (12)-(14)) → any strongly measurable Ĥ on [0,1] with ‖Ĥ(τ)‖ ≤ J satisfying the moment conditions (14); reason: the paper Ĥ (piecewise constant) is an instance; (17)-(19) use only (14) and the norm bound
--   - generalization: "Assume that the Magnus expansion … converges; a sufficient condition is JT < π" → no convergence hypothesis; reason: Ω_1(T) is a plain integral; convergence matters only for the higher terms of Eq. (23)
--   - generalization: K ≥ 1 → any K ∈ ℕ; reason: K = 0 is an extra instance (‖Ω_1‖ ≤ e^{2T}JT)
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, End Matter, Eq. (20), p. 8

import Mathlib
import Definitions.hex_e7.hex_98.Def_HighOrderDD_Magnus

set_option autoImplicit false

open MeasureTheory Nat

namespace HighOrderDD

/-- **Eq. (20)** (arXiv:2602.05343v2, End Matter, Eqs. (15)-(20), p. 8). Let `H_0` have norm at
most `1`, let the toggling-frame interaction `Ĥ` on normalized time be bounded by `J` and satisfy
the order-`K` operator moment conditions `∫_0^1 τ^m Ĥ(τ) dτ = 0`, `m < K` (Eq. (14)). Then for
every `T > 0` the first Magnus term `Ω_1(T) = -i ∫_0^T e^{iH_0t} Ĥ(t/T) e^{-iH_0t} dt` satisfies
`‖Ω_1(T)‖ ≤ 2^K e^{2T} / (K + 1)! · J T^{K+1}`. -/
theorem eq_20 {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (H0 : A) (hH0 : ‖H0‖ ≤ 1) (J : ℝ) (Hhat : ℝ → A)
    (hmeas : AEStronglyMeasurable Hhat (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hbound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖Hhat τ‖ ≤ J) (K : ℕ)
    (hmom : ∀ m < K, ∫ τ in (0 : ℝ)..1, (τ ^ m) • Hhat τ = 0) (T : ℝ) (hT : 0 < T) :
    ‖magnusOne H0 Hhat T‖ ≤ 2 ^ K * Real.exp (2 * T) / (K + 1)! * J * T ^ (K + 1) := by sorry

end HighOrderDD
