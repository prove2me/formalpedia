-- Prove2me | Theorems.hex_23.hex_34.Thm_DecCosetMoE_corollary_2
-- name    : DecCosetMoE.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:38.257685+00:00
-- url     : https://prove2.me/theorems/2334e9ac-2a92-58fb-9488-c114a4eb5c90
-- title:
--   Corollary 2 (Coset-UE is unconditionally unclonable-indistinguishable)
-- statement:
--   For every $n\ge1$, Coset-UE is an unconditional $\frac12\sqrt{2^{2n}/((2^{2n}-1)(2^{2n-1}-1))}$-unclonable indistinguishable encryption scheme: every computationally unbounded adversary of Definition 9 wins the unclonable-indistinguishable experiment with probability at most $\frac12$ plus this quantity.
--
--   Differences from the source:
--   - reading: n = n(λ) a polynomial (the experiment samples from A∖{0}, A^⊥∖{0}) → n ≥ 1; reason: for n = 0 the sampling sets are empty and the experiment is undefined; every λ is covered through its n
--   - encoding: arbitrary finite-dimensional Hilbert spaces H_B, H_C → ℂ^{dB}, ℂ^{dC} for arbitrary dB, dC (index types Fin dB, Fin dC); reason: every finite-dimensional space is isomorphic to some ℂ^d; no instance changes
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Corollary 2, p. 63

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

/-- **Corollary 2** (arXiv:2608.18841v2, Corollary 2, p. 63). For every `n ≥ 1`, the encryption
scheme Coset-UE is an unconditional
`(1/2)·√(2^{2n} / ((2^{2n} − 1)(2^{2n−1} − 1)))`-unclonable indistinguishable encryption scheme:
every (computationally unbounded) adversary in the unclonable-indistinguishable experiment
(Definition 10) wins with probability at most `1/2` plus this quantity. -/
theorem corollary_2 (n : ℕ) (hn : 1 ≤ n) : UISecure (cosetUE n) (epsDCMOE n) := by sorry

end DecCosetMoE
