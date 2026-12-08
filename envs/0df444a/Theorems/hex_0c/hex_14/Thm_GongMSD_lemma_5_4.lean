-- Prove2me | Theorems.hex_0c.hex_14.Thm_GongMSD_lemma_5_4
-- name    : GongMSD.lemma_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:19:01.538201+00:00
-- url     : https://prove2.me/theorems/0c14a0ec-3435-5c8a-97ad-4c88f51c7d68
-- title:
--   Lemma 5.4 — one-point codes are $\Lambda_\Gamma$-triorthogonal spaces for a $\Gamma\in C_L(D,(n+g-2)Q)^\perp$ of weight $\ge n-g$
-- statement:
--   Let $\chi$ be a smooth projective curve of genus $g$ over $\mathbb F_q$ ($\mathrm{char}=p$), given by its function field with full constant field $\mathbb F_q$; $D=P_1+\cdots+P_n$ distinct rational points, $Q\notin\mathrm{supp}D$ rational, $n>g$, $H=(n+g-2)Q$. There is a nonzero $\Gamma\in C_L(D,H)^\perp$ with $\mathrm{wt}(\Gamma)\ge n-g$ (so at most $g$ zero entries) such that for all $s,t,u$ powers of $p$ and every $r\ge0$ with $(s+t+u)r\le n+g-2$, $C_L(D,rQ)$ is $\Lambda_\Gamma$-triorthogonal for $\lambda=x^sy^tz^u$.
--
--   Differences from the source:
--   - encoding: smooth projective curve of genus $g$ over $\mathbb F_q$ and its rational points → an algebraic function field $K/\mathbb F_q$ with full constant field, presented through a separating element (published RiemannRoch chain), places of degree one, genus $\max_D(\deg D+1-\ell(D))$; reason: App. B.1's setting; every function field over $\mathbb F_q$ has a separating presentation
--   - encoding: $r$ → $r\in\mathbb N$; reason: for $r<0$, $L(rQ)=0$ and the claim is trivial
--   - reading: "There exists … Γ … If $(s+u+t)r\le n+g-2$ then …" → one $\Gamma$ for all $(s,t,u,r)$; reason: the proof's $\Gamma$ depends only on $H$
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Lemma 5.4, p. 45

import Mathlib
import Definitions.hex_bf.hex_5c.Def_GongMSD_AGCodes

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

open scoped Polynomial RatFunc
open FunctionField.Chart


/-- **Lemma 5.4** (one-point codes are `λ`-triorthogonal spaces; arXiv:2608.09727v1, p. 45). Let the
smooth projective curve `χ` of genus `g` over `F_q` (`char = p`) be given by its function field
`K/k` (full constant field `k = F_q`), `D = P_1 + ⋯ + P_n` distinct rational places, `Q ∉ supp D`
rational, `n > g`, `H = (n + g - 2)Q`. There is a nonzero `Γ ∈ C_L(D, H)^⊥` with `wt Γ ≥ n - g` (so at
most `g` zero entries) such that for all `s, t, u` powers of `p` and every `r ≥ 0` with
`(s + t + u) r ≤ n + g - 2`, `C_L(D, rQ)` is `Λ_Γ`-triorthogonal for `λ = x^s y^t z^u`. -/
theorem lemma_5_4 (k K : Type*) [Field k] [Fintype k] [DecidableEq k] [Field K] [Algebra k K] [Algebra k[X] K]
    [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
    [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K] (p : ℕ) [CharP k p] {n : ℕ}
    (P : Fin n → PlaceA k K) (hP : Function.Injective P) (hPr : ∀ i, IsRationalPlace k K (P i))
    (Q : PlaceA k K) (hQ : IsRationalPlace k K Q) (hQD : ∀ i, P i ≠ Q) (hn : genus k K < n) :
    ∃ Γ : Fin n → k,
      Γ ∈ orthSpace (agCode k K P (onePointDivisor k K Q ((n : ℤ) + genus k K - 2))) ∧ Γ ≠ 0 ∧
      n - genus k K ≤ hammingNorm Γ ∧ (Finset.univ.filter fun i => Γ i = 0).card ≤ genus k K ∧
      ∀ e : Fin 3 → ℕ, (∀ j, ∃ t : ℕ, e j = p ^ t) → ∀ r : ℕ,
        (((e 0 + e 1 + e 2) * r : ℕ) : ℤ) ≤ (n : ℤ) + genus k K - 2 →
          IsLambdaOrth e Γ (agCode k K P (onePointDivisor k K Q r)) := by sorry

end GongMSD
