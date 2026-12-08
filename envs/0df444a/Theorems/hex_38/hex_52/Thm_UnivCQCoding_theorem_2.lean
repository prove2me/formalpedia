-- Prove2me | Theorems.hex_38.hex_52.Thm_UnivCQCoding_theorem_2
-- name    : UnivCQCoding.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:29.03265+00:00
-- url     : https://prove2.me/theorems/38522304-90f2-590a-8268-cc82e5f3dcaf
-- title:
--   Theorem 2 — universally achievable random-coding bound with constant-composition codebooks (sandwiched Augustin information)
-- statement:
--   **Theorem 2** (Universally achievable random-coding bound with constant composition codebooks). Let $P$ be a probability distribution on a finite alphabet $\mathcal X$, $d$ the output dimension, and $0\le R\le H(P)$. There exist a fixed sequence of codebooks with constant composition $\{P_n\}_n$, $P_n\to P$, and decoders such that the decoding error satisfies
--
--   $$\liminf_{n\to\infty}-\frac1n\log P_e^n(P_n,R,W)\ge\sup_{1/2\le\alpha<1}\frac{\alpha-1}\alpha\big(R-\tilde I^{\rm Aug}_\alpha(P;W)\big)$$
--
--   for every classical-quantum channel $W:\mathcal X\to\mathrm D(\mathbb C^d)$.
--
--   The types, codebooks and decoders are chosen before the channel and do not depend on it. For every $n$ the codebook is a list of $M_n=\lceil e^{nR}\rceil$ codewords, all of type $P_n$ and, when $R<H(P)$, pairwise distinct for all large $n$, and the decoder a POVM on $(\mathbb C^d)^{\otimes n}$.
--
--   Differences from the source:
--   - reading: $M_n:=2^{nR}$ (p. 2) with all logarithms natural (p. 7) → $M_n=\lceil e^{nR}\rceil$; reason: logarithms are natural (p. 7) and the proof (C73)-(C82) uses natural-log rates; with the literal $2^{nR}$ the effective rate would be $R\log2$
--   - reading: codebook $\mathcal C_n=\{x^n(1),\dots,x^n(M_n)\}\subseteq\mathcal X^n$ for every $n$ → a list of codewords, pairwise distinct for all sufficiently large $n$ when $R<H(P)$ and not required to be distinct at $R=H(P)$; reason: a set of $\lceil e^{nR}\rceil$ strings of one type cannot exist for small $n$ ($|T^1_{P_1}|=1$), and the paper's codebooks exist for sufficiently large $n$ (Lemma S.12); at $R=H(P)$ with $P$ uniform, $\lceil e^{nR}\rceil$ exceeds every $|T^n_{P_n}|$, while the bound there is at most $0$ and so trivial
--   - encoding: Hilbert space $H$ → $\mathbb C^d$ for a fixed $d$; the channel is quantified after the code; reason: every finite-dimensional Hilbert space is some $\mathbb C^d$; the quantifier order is the paper's "fixed sequence … for any channel"
--   - encoding: error exponents $-\frac1n\log P_e$ with $-\log0=+\infty$ → values in `EReal`, `liminf`/`limsup` along `atTop`; reason: Lean convention for extended reals; same instances
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Theorem 2, p. 4

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Theorem 2** (Universally achievable random-coding bound with constant composition
codebooks; arXiv:2610.01941v1, Theorem 2, p. 4). Let `P` be a probability distribution and
`0 ≤ R ≤ H(P)`. There exist a fixed sequence of constant-composition codebooks, of types
`{Pₙ}` with `Pₙ → P`, and decoders such that, for any classical-quantum channel `W`,
`liminf_{n→∞} −(1/n) log P_e^n(Pₙ,R,W) ≥ sup_{1/2≤α<1} ((α−1)/α)(R − Ĩ^Aug_α(P;W))` (6).

The alphabet `X` and the output dimension `d` are fixed; the types, codebooks and decoders are
chosen before the channel `W : X → D(ℂ^d)` and do not depend on it. For every `n` the codebook
is a list of `Mₙ = ⌈e^{nR}⌉` codewords (natural logarithm), all of type `Pₙ` and, when
`R < H(P)`, pairwise distinct for all large `n`, and the decoder a
POVM on `(ℂ^d)^{⊗n}`. `H(P)` is the Shannon entropy, `Ĩ^Aug_α` the sandwiched Rényi Augustin
information (A12); exponents in `EReal` (`−log 0 = +∞`). -/
theorem theorem_2 {X : Type*} [Fintype X] [DecidableEq X] (d : ℕ)
    (P : X → ℝ) (hP : IsProb P) (R : ℝ) (hR0 : 0 ≤ R) (hRH : R ≤ shannon P) :
    ∃ Pn : ℕ → X → ℝ, Filter.Tendsto Pn Filter.atTop (nhds P) ∧
      ∃ word : (n : ℕ) → Fin ⌈Real.exp (n * R)⌉₊ → Fin n → X,
        (∀ n m, HasType (word n m) (Pn n)) ∧
        (R < shannon P → ∀ᶠ n in Filter.atTop, Function.Injective (word n)) ∧
        ∃ dec : (n : ℕ) → Fin ⌈Real.exp (n * R)⌉₊ → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
          (∀ n, IsPOVM (dec n)) ∧
          ∀ W : X → Matrix (Fin d) (Fin d) ℂ, (∀ x, IsDensity (W x)) →
            (⨆ α : Set.Ico (1 / 2 : ℝ) 1,
                (((α - 1) / α : ℝ) : EReal) * ((R : EReal) - augSandwiched α P W)) ≤
              Filter.liminf (fun n => errExp n (errProb W (word n) (dec n))) Filter.atTop := by sorry

end UnivCQCoding
