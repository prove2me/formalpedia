-- Prove2me | Theorems.hex_45.hex_10.Thm_DecCosetMoE_corollary_12
-- name    : DecCosetMoE.corollary_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:56.700852+00:00
-- url     : https://prove2.me/theorems/4510ffa2-c83f-5e05-a186-0c164b92bb0a
-- title:
--   Corollary 12 (Identical-uniform oracular pseudorandomness-style copy protection)
-- statement:
--   Assume post-quantum iO and post-quantum one-way functions. Let $\ell_{in}=\lambda^\epsilon$ and suppose Circ is two-point pseudorandomness-style puncturable for $(D_{Circ},\mathrm{Samp}^{pr}_{IDU})$. Then there is a copy-protection scheme for Circ with oracular pseudorandomness-style security for $(D_{Circ},\mathrm{Samp}^{pr}_{IDU})$.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: post-quantum one-way functions (not defined in the paper) → IsPQOWF: deterministic polynomial-time f with negligible inversion probability for QPT inverters on uniform inputs; reason: standard definition (§3.1: "one-way functions means post-quantum secure one-way functions")
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - encoding: ℓin = λ^ϵ → ℓin(λ) = ⌈λ^ϵ⌉; reason: lengths are natural numbers
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Corollary 12, p. 99

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Corollary 12 (Identical-uniform oracular pseudorandomness-style copy protection)**
(arXiv:2608.18841v2, Corollary 12, p. 99). Assume post-quantum iO and post-quantum one-way
functions. Let `ℓin = λ^ϵ` (`ϵ > 0`, rounded up), and suppose `Circ` is two-point
pseudorandomness-style puncturable for `(D_Circ, Samp^{pr}_{IDU})` (`x ← X_λ` uniform, `b ← {0,1}`,
output `(x, x, b, b)`). Then there exists a copy-protection scheme for `Circ` satisfying oracular
pseudorandomness-style security for `(D_Circ, Samp^{pr}_{IDU})`. -/
theorem corollary_12 (G : GateSet) (hG : IsStdGateSet G) (hiO : IOExists G) (hOWF : OWFExists G)
    (ε : ℝ) (hε : 0 < ε) (K : KeyedClass) (hK : K.PolySize)
    (hlin : ∀ lam : ℕ, K.lin lam = ⌈(lam : ℝ) ^ ε⌉₊) (hlout : PolyBounded K.lout) (Dk Du Samp : QAlg G)
    (hDk : ∀ lam, ∀ k ∈ (Dk.outDist noO (unary lam)).support, k ∈ K.keys lam)
    (hDu : ∀ lam, Du.outDist noO (unary lam) = unifBits (K.lin lam)) (hSamp : IsSampPrIDD Samp Du)
    (hpunct : ∃ (punct : BCirc → List Str → BCirc) (sz : ℕ → ℕ), PolyBounded sz ∧
      PRPuncturable G K Dk Samp punct sz) :
    ∃ CP : UPOScheme, IsCP G CP K.mem ∧ PRCPSecure G true CP K Dk Samp := by sorry

end DecCosetMoE
