-- Prove2me | Theorems.hex_36.hex_f1.Thm_NoisyStorageOT_lemma_1
-- name    : NoisyStorageOT.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:09.395734+00:00
-- url     : https://prove2.me/theorems/36f11037-184c-5418-90ee-bf44398d5ec8
-- title:
--   Lemma 1: $d(F(X)|F,\rho_E)\le2^{\ell/2-1}\sqrt{P_g(X|\rho_E)}$ and, with $k$ classical bits $D$, $d(F(X)|F,D,\rho_E)\le2^{(\ell+k)/2-1}\sqrt{P_g(X|\rho_E)}$ (Eq. (3))
-- statement:
--   Let $\mathcal F$ be a two-universal class of functions $\{0,1\}^n\to\{0,1\}^\ell$, and let $F$ be uniform on $\mathcal F$ and independent of the state. Here $P_g(X|\rho_E)=\sup_M\sum_xP_X(x)\mathrm{Tr}(M_x\rho^x_E)$ is the guessing probability (the first sentence of Lemma 1, the definition `guessProb`).
--
--   1. For every cq-state $\rho_{XE}$ with $X\in\{0,1\}^n$ and finite-dimensional $E$: $d(F(X)|F,\rho_E)\le2^{\ell/2-1}\sqrt{P_g(X|\rho_E)}$.
--   2. **Eq. (3).** For every $k$ and every ccq-state $\rho_{XDE}$ with $X\in\{0,1\}^n$ and $D\in\{0,1\}^k$ (additional classical information about $X$): $d(F(X)|F,D,\rho_E)\le2^{(\ell+k)/2-1}\sqrt{P_g(X|\rho_E)}$, where $P_g(X|\rho_E)$ is computed for the reduced state of $(X,E)$.
--
--   Differences from the source:
--   - encoding: cq- and ccq-states → their blocks $P_X(x)\rho^x_E$, $P_{XD}(x,\delta)\rho^{x,\delta}_E$; reason: the same objects
--   - reading: "an additional $k$ bits of classical information $D$ about $X$" → $D\in\{0,1\}^k$ jointly distributed with $(X,E)$ in an arbitrary ccq-state; $P_g$ of the reduced cq-state of $(X,E)$; reason: the right-hand side of (3) is $P_g(X|\rho_E)$ without $D$, as printed
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Lemma 1

import Mathlib
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_6d.hex_d1.Def_NoisyStorageOT_TwoUniversal

/-!
# NoisyStorageOT.lemma_1

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Lemma 1 (p. 3), including Eq. (3).

"Lemma 1 For a measurement `M` with POVM elements `{M_x}_{x∈𝒳}` let `p^M_{y|x} = Tr M_y ρ^x_E` …
Then `P_g(X|ρ_E) = sup_M ∑_x P_X(x) p^M_{x|x}` is the maximal average success probability of
guessing `x ∈ 𝒳` given the reduced state `ρ_E` of the cq-state `ρ_XE`. We have
`d(F(X)|F, ρ_E) ≤ 2^{ℓ/2 − 1} √(P_g(X|ρ_E))`. If we have an additional `k` bits of classical
information `D` about `X`, we can bound `d(F(X)|F, D, ρ_E) ≤ 2^{(ℓ+k)/2 − 1} √(P_g(X|ρ_E))`. (3)"

`F` is uniform on a two-universal class `𝓕` of functions `{0,1}^n → {0,1}^ℓ` and independent of
the state. In the second conjunct `ρ x δ` are the blocks of a ccq-state of `(X, D, E)`, and
`P_g(X|ρ_E)` is taken for the reduced cq-state of `(X, E)` (blocks `∑_δ ρ x δ`).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem lemma_1 {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) (h𝓕 : IsTwoUniversal 𝓕) :
    (∀ {E : Type} [Fintype E] [DecidableEq E] (σ : (Fin n → Bool) → Matrix E E ℂ),
      IsCQState σ →
        nonUniformity (hashedState 𝓕 σ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * Real.sqrt (guessProb σ)) ∧
    (∀ (k : ℕ) {E : Type} [Fintype E] [DecidableEq E]
      (ρ : (Fin n → Bool) → (Fin k → Bool) → Matrix E E ℂ),
      IsCQState (fun p : (Fin n → Bool) × (Fin k → Bool) => ρ p.1 p.2) →
        nonUniformity (hashedStateSide 𝓕 ρ) ≤
          (2 : ℝ) ^ (((ℓ : ℝ) + (k : ℝ)) / 2 - 1) *
            Real.sqrt (guessProb (fun x => ∑ δ, ρ x δ))) := by sorry

end NoisyStorageOT
