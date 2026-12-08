-- Prove2me | Theorems.hex_35.hex_7f.Thm_DecCosetMoE_corollary_5
-- name    : DecCosetMoE.corollary_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:20.791478+00:00
-- url     : https://prove2.me/theorems/357f10de-c840-5dde-af39-c3715cedec10
-- title:
--   Corollary 5 (Copy protection for point functions)
-- statement:
--   Assume post-quantum iO and the quantum hardness of LWE. For every $c>0$ and every QPT-samplable $D$ over $X_\lambda$ with $\tilde H_\infty(D_\lambda)\ge\lambda^c$, point functions with point from $D_\lambda$ have a copy-protection scheme with identical-challenge point-function security w.r.t. $D$. Moreover, if $D_\lambda$ is uniform over $\{0,1\}^{\ell_{in}}$ with $\ell_{in}=\lambda^\epsilon$, LWE can be replaced with post-quantum one-way functions.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: the quantum hardness of LWE (never defined in the paper) → LWELossy: the conclusion of Theorem 11 (injective/lossy families with ℓimg ≤ λ^{2c/3} for every c > 0 and polynomially bounded ℓin ≥ λ^c); reason: the paper uses LWE only through Theorem 11 (p. 26); LWE implies LWELossy by Theorem 11, so the Lean statement implies the printed one
--   - reading: post-quantum one-way functions (not defined in the paper) → IsPQOWF: deterministic polynomial-time f with negligible inversion probability for QPT inverters on uniform inputs; reason: standard definition (§3.1: "one-way functions means post-quantum secure one-way functions")
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - generalization: the canonical circuits P_{A+s} (and P_{m,r}, Q_0, Q_1) → any deterministic polynomial-time circuit construction with that functionality and a size depending only on λ (and the hard-coded circuits' sizes); reason: the paper fixes no circuit; the canonical one is an instance
--   - encoding: ℓin = λ^ϵ → ℓin(λ) = ⌈λ^ϵ⌉; reason: lengths are natural numbers
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Corollary 5, p. 93

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Corollary 5 (Copy-protection for point functions)** (arXiv:2608.18841v2, Corollary 5, p. 93).
Assume post-quantum iO and the quantum hardness of LWE (read as Theorem 11's injective/lossy
functions). For every `c > 0` and every QPT-samplable `D` over `X_λ` with `H̃∞(D_λ) ≥ λ^c`, point
functions with point sampled from `D_λ` have a copy-protection scheme satisfying identical-challenge
point-function security with respect to `D`. Moreover, when `D_λ` is uniform over `{0,1}^{ℓin(λ)}`
with `ℓin = λ^ϵ` (`ϵ > 0`, rounded up), LWE can be replaced with post-quantum one-way functions. -/
theorem corollary_5 (G : GateSet) (hG : IsStdGateSet G) (hiO : IOExists G) :
    (LWELossy G → ∀ c : ℝ, 0 < c → ∀ lin : ℕ → ℕ, PolyBounded lin → ∀ Ds : QAlg G,
      SamplesX Ds lin → (∀ lam : ℕ, (lam : ℝ) ^ c ≤ minEnt (Ds.outDist noO (unary lam))) →
      ∀ (pt : Str → BCirc) (sz : ℕ → ℕ), PointBuilder.Valid pt lin sz → PolyBounded sz →
        ∃ CP : UPOScheme, IsCP G CP (fun lam C => ∃ y : Str, y.length = lin lam ∧ C = pt y) ∧
          PFSecure G CP pt Ds) ∧
    (OWFExists G → ∀ ε : ℝ, 0 < ε → ∀ lin : ℕ → ℕ, (∀ lam : ℕ, lin lam = ⌈(lam : ℝ) ^ ε⌉₊) →
      ∀ Ds : QAlg G, (∀ lam, Ds.outDist noO (unary lam) = unifBits (lin lam)) →
      ∀ (pt : Str → BCirc) (sz : ℕ → ℕ), PointBuilder.Valid pt lin sz → PolyBounded sz →
        ∃ CP : UPOScheme, IsCP G CP (fun lam C => ∃ y : Str, y.length = lin lam ∧ C = pt y) ∧
          PFSecure G CP pt Ds) := by sorry

end DecCosetMoE
