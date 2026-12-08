-- Prove2me | Theorems.hex_3f.hex_f5.Thm_UnivCQCoding_proposition_S_14
-- name    : UnivCQCoding.proposition_S_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:02.946058+00:00
-- url     : https://prove2.me/theorems/3ff5877b-d6fb-51d6-822b-5c07efc40e87
-- title:
--   Proposition S.14 — quotient-decoder error bound $(M_n-1)^se^{s\delta}\operatorname{Tr}[\rho S^{-s}]$ on a good codebook
-- statement:
--   **Proposition S.14.** Let $P$ be an $n$-type, $0<R<H(P)$, $\delta>0$, and $\mathcal C_n=\{x^n(1),\dots,x^n(M_n)\}\subseteq T^n_P$ a $(P,R,\delta)$-good codebook (Definition S.11). Let $\{S_{x^n}\}_{x^n\in T^n_P}$ be positive definite operators on $(\mathbb C^d)^{\otimes n}$ with $U_\pi S_{x^n}U_\pi^\dagger=S_{\pi(x^n)}$ (C7) and $\|\bar S\|\le1$, $\bar S=|T^n_P|^{-1}\sum_{x^n\in T^n_P}S_{x^n}$ (C8). Then for every classical-quantum channel $W$, every codeword $x^n(m)$ and every $s\in(0,1]$, the quotient decoder $\Lambda_m=S_{x^n(m)}/\sum_{m'}S_{x^n(m')}$ satisfies
--
--   $$1-\operatorname{Tr}[\rho_{x^n(m)}\Lambda_m]\le(M_n-1)^se^{s\delta}\operatorname{Tr}\big[\rho_{x^n(m)}S_{x^n(m)}^{-s}\big].$$
--
--   Differences from the source:
--   - generalization: "$\mathcal C_n$ a $(P,R,\delta_1(n))$-codebook in Lemma S.12 … for sufficiently large $n$" → every $n$, every $\delta>0$ and every $(P,R,\delta)$-good codebook; reason: Lemma S.12 (quoted) only supplies existence for large $n$; the proof (C10)-(C18) uses goodness through Lemma S.13 and $|T^n_P|\le e^{nH(P)}$ only; the printed case is a special case. (C16) writes $\delta(n)$ for $\delta_1(n)$
--   - encoding: codebook $\mathcal C_n$ with messages $m$ → an injective list $x^n(\cdot)$ whose image is the good codebook; reason: same codebook, enumerated
--   - encoding: family $\{S_{x^n}\}_{x^n\in T^n_P}$ → a function on all strings with conditions on $T^n_P$; reason: values outside $T^n_P$ are never used
--   - encoding: quotient (C5) → entrywise Bochner integral over $\lambda\in(0,\infty)$; reason: the integrand is integrable for $B>0$; same operator
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Proposition S.14, p. 19

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences
import Definitions.hex_db.hex_0f.Def_UnivCQCoding_UniversalDecoder

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Proposition S.14** (arXiv:2610.01941v1, Proposition S.14, pp. 19-20). Let `Cₙ` be a
`(P,R,δ)`-good codebook (Definition S.11), and `{S_{xⁿ}}_{xⁿ∈T^n_P}` a family of positive
definite operators on `H^{⊗n}` satisfying the covariance condition `U_π S_{xⁿ} U_π^† = S_{π(xⁿ)}`
(C7) and `‖S̄‖ ≤ 1`, `S̄ = |T^n_P|⁻¹ ∑_{xⁿ∈T^n_P} S_{xⁿ}` (C8). Then for any codeword
`xⁿ(m) ∈ Cₙ`, the quotient decoder `Λₘ = S_{xⁿ(m)} / ∑_{m'} S_{xⁿ(m')}` (C6) satisfies
`1 − Tr[ρ_{xⁿ(m)} Λₘ] ≤ (Mₙ − 1)^s e^{sδ} Tr[ρ_{xⁿ(m)} S_{xⁿ(m)}^{−s}]` for all `s ∈ (0,1]` (C9).

`P` is an `n`-type, `0 < R < H(P)`, `δ > 0`; the codebook is enumerated without repetition by
`word : Fin Mₙ → T^n_P`; `W` is any cq channel on `ℂ^d`; `U_π` permutes tensor factors and
`π(xⁿ)` positions (`permOp`, `permString`); `‖·‖` is the operator norm; `S^{−s}` by functional
calculus. Stated for every `n` and every good codebook. -/
theorem proposition_S_14 {X : Type*} [Fintype X] [DecidableEq X] (d n : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (hP : IsNType n P) (R δ : ℝ) (hR0 : 0 < R) (hRH : R < shannon P) (hδ : 0 < δ)
    (M : ℕ) (word : Fin M → Fin n → X) (hinj : Function.Injective word)
    (hgood : IsGoodCodebook n P R δ (Finset.univ.image word))
    (S : (Fin n → X) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hSpos : ∀ x ∈ typeClass n P, (S x).PosDef)
    (hScov : ∀ π : Equiv.Perm (Fin n), ∀ x ∈ typeClass n P,
      permOp π * S x * (permOp π)ᴴ = S (permString π x))
    (hSnorm : opNorm (((1 / ((typeClass n P).card : ℝ) : ℝ) : ℂ) •
      ∑ x ∈ typeClass n P, S x) ≤ 1) :
    ∀ m : Fin M, ∀ s : ℝ, 0 < s → s ≤ 1 →
      1 - retr (chanOut W (word m) * quotientDecoder S word m) ≤
        ((M : ℝ) - 1) ^ s * Real.exp (s * δ) *
          retr (chanOut W (word m) * mpow (S (word m)) (-s)) := by sorry

end UnivCQCoding
