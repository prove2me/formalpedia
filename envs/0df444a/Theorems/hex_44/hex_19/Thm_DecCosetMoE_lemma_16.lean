-- Prove2me | Theorems.hex_44.hex_19.Thm_DecCosetMoE_lemma_16
-- name    : DecCosetMoE.lemma_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:50.185595+00:00
-- url     : https://prove2.me/theorems/44195579-0ea3-5811-b83a-9fb619fdab51
-- title:
--   Lemma 16 (corrected: n with λ^c ≥ 16n + 4λ^{2c/3} + 3) — statistical simulation of the pre-split auxiliary information
-- statement:
--   For the auxiliary-information generator and simulator of the proof of Theorem 24 — built from a correlated UPO sampler with $\lambda^c$-entropic marginals, an injective/lossy family with $\ell_{img}\le\lambda^{2c/3}$ and a universal hash family to $\{0,1\}^m$, $m=8n$ — and for all sufficiently large $\lambda$: for every $2n$-dimensional $A\le\mathbb F_2^{4n}$, $u\in A\setminus\{0\}$, $v\in A^\perp\setminus\{0\}$, the real and simulated distributions of $(pp,z_{1,B},z_{1,C})$ are within statistical distance $\varepsilon=2^{-\lambda^{2c/3}}$, provided $n$ satisfies $\lambda^c\ge16n+4\lambda^{2c/3}+3$ for all large $\lambda$ (e.g. $n=\lceil\lambda^c/32\rceil$).
--
--   Differences from the source:
--   - correction: n := ⌈λ^c/3⌉ (p. 82) together with the claim "for all sufficiently large λ, λ^c ≥ 2m + 2ℓimg + 2log(1/ε) + 3" with m = 8n (p. 84) → n is any function with 16n + 4λ^{2c/3} + 3 ≤ λ^c eventually; reason: with n = ⌈λ^c/3⌉ the inequality fails for every λ (2m ≈ 5.3λ^c > λ^c) and the lemma is false: for c = 1, ℓin = λ and Samp outputting x_B = x_C = x uniform on {0,1}^λ (z_aux = w = ⊥, b_B = b_C uniform), the strings (str_B ⊕ msg, str_C ⊕ msg) = (h_B(x), h_C(x)) take at most 2^λ of the 2^{2m} values, so the statistical distance is at least 1 − 2^{λ−2m} ≥ 1/2 > ε for λ ≥ 2; the repaired hypothesis is exactly the inequality the proof uses (see DISPROOF.md)
--   - reading: "for every fixed A, u, v … statistical distance at most ε" → for all sufficiently large λ (eventually), for every A, u, v; reason: the proof's parameter inequality is asserted for all sufficiently large λ
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 16, p. 88

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Lemma 16 (Statistical simulation of the pre-split auxiliary information)**
(arXiv:2608.18841v2, Lemma 16, p. 88), corrected. For the auxiliary-information generator and
simulator of the proof of Theorem 24 — built from a correlated UPO sampler with `λ^c`-entropic
marginals, an injective/lossy family with `ℓimg ≤ λ^{2c/3}` and a universal hash family to
`{0,1}^m`, `m = 8n` — and for all sufficiently large `λ`, for every `2n`-dimensional `A ≤ 𝔽₂^{4n}`,
`u ∈ A ∖ {0}`, `v ∈ A^⊥ ∖ {0}`, the real and simulated distributions of `(pp, z_{1,B}, z_{1,C})`
(eq. (95)) are within statistical distance `ε = 2^{−λ^{2c/3}}`. The parameter `n` is required to
satisfy `λ^c ≥ 16n + 4λ^{2c/3} + 3` eventually, which is the inequality
`λ^c ≥ 2m + 2ℓimg + 2 log(1/ε) + 3` the proof uses (p. 84); the printed `n = ⌈λ^c/3⌉` violates it
(see the Differences). -/
theorem lemma_16 (G : GateSet) (c : ℝ) (hc : 0 < c) (n : ℕ → ℕ)
    (hn : ∀ᶠ lam : ℕ in Filter.atTop,
      16 * (n lam : ℝ) + 4 * (lam : ℝ) ^ (2 * c / 3) + 3 ≤ (lam : ℝ) ^ c)
    (lin : ℕ → ℕ) (Samp : QAlg G) (hSamp : CorrSampler Samp lin fun lam => (lam : ℝ) ^ c)
    (LF : LossyFam) (hLF : IsLossyFam G LF lin fun lam => (lam : ℝ) ^ (2 * c / 3))
    (H : HashFam) (hH : IsUniversalHash H lin fun lam => 8 * n lam) :
    ∀ᶠ lam : ℕ in Filter.atTop, ∀ A ∈ subspacesDim (4 * n lam) (2 * n lam),
      ∀ u ∈ A.erase 0, ∀ v ∈ (perpF A).erase 0,
        sdist ((thm24Aux Samp LF H).preReal lam (subDesc A) (f2Str u) (f2Str v))
          ((thm24Aux Samp LF H).preSim (thm24Sim Samp n) lam) ≤ (2 : ℝ) ^ (-(lam : ℝ) ^ (2 * c / 3)) := by sorry

end DecCosetMoE
