-- Prove2me | Theorems.hex_0f.hex_2a.Thm_NoisyStorageOT_lemma_2
-- name    : NoisyStorageOT.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:36.565149+00:00
-- url     : https://prove2.me/theorems/0f2a7e75-90dc-5711-8b61-a5c563d8cd72
-- title:
--   Lemma 2: for product encodings of a uniform $X\in\{0,1\}^n$, $P_g(X|\rho_E)=\prod_iP_g(X_i|\rho_{E_i})$, achieved by measuring each register separately
-- statement:
--   Let $\rho^b_{E_i}$ ($b\in\{0,1\}$, $i=1,\dots,n$) be density operators on finite-dimensional registers $E_i$. Let $\rho_{XE}$ be the cq-state with $X$ uniform on $\{0,1\}^n$ and $\rho^x_E=\rho^{x_1}_{E_1}\otimes\cdots\otimes\rho^{x_n}_{E_n}$. Then
--   $$P_g(X|\rho_E)=\prod_{i=1}^nP_g(X_i|\rho_{E_i}),$$
--   where $P_g(X_i|\rho_{E_i})$ is the guessing probability of a uniform bit from $\rho^0_{E_i},\rho^1_{E_i}$. Moreover, there are POVMs $\{M^i_0,M^i_1\}$ on the single registers whose product POVM $\{M^1_{x_1}\otimes\cdots\otimes M^n_{x_n}\}$ attains this value.
--
--   Differences from the source:
--   - reading: "which can be achieved by measuring each register separately" → there are single-register POVMs whose product POVM attains $\prod_iP_g(X_i|\rho_{E_i})$; reason: measuring each register separately and outputting the outcomes is the product POVM
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Lemma 2

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ

/-!
# NoisyStorageOT.lemma_2

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Lemma 2 (p. 3; restated and proved on p. 9).

"Lemma 2 Let `ρ_XE` be a cq-state with uniformly distributed `X = x ∈ {0,1}^n` and
`ρ^x_E = ρ^{x_1}_{E_1} ⊗ … ⊗ ρ^{x_n}_{E_n}`. Then the maximum probability of guessing `x` given state
`ρ_E` is `P_g(X|ρ_E) = ∏_{i=1}^n P_g(X_i|ρ_{E_i})`, which can be achieved by measuring each register
separately."

Register `E_i` has dimension `d i`; `ρ i b = ρ^b_{E_i}` are density operators. The second conjunct
is the attainment by a product of single-register POVMs.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem lemma_2 {n : ℕ} {d : Fin n → ℕ}
    (ρ : (i : Fin n) → Bool → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hρ : ∀ i b, WildeQIT.IsDensityOperator (ρ i b)) :
    guessProb (fun x : Fin n → Bool => ((2 : ℂ) ^ n)⁻¹ • piTensor (fun i => ρ i (x i))) =
        ∏ i, guessProb (fun b : Bool => (1 / 2 : ℂ) • ρ i b) ∧
    ∃ M : (i : Fin n) → Bool → Matrix (Fin (d i)) (Fin (d i)) ℂ, (∀ i, IsPOVM (M i)) ∧
      ∑ x : Fin n → Bool, ((piTensor (fun i => M i (x i)) *
          (((2 : ℂ) ^ n)⁻¹ • piTensor (fun i => ρ i (x i)))).trace).re =
        ∏ i, guessProb (fun b : Bool => (1 / 2 : ℂ) • ρ i b) := by sorry

end NoisyStorageOT
