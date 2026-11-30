-- Prove2me | Theorems.hex_26.hex_88.Thm_CentralStrQ_Supplement_lemma_6_5
-- name    : CentralStrQ.Supplement.lemma_6_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:24.850143+00:00
-- url     : https://prove2.me/theorems/268868ab-f856-55d1-94b4-09605ba2f6c6
-- title:
--   Lemma 6.5 — prefix contraction mapping queries under the alphabet mapping
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_1\ge\sigma_2$ and $k=\lceil\log_{\sigma_2}\sigma_1\rceil$, and let $\mathrm{map}_{\sigma_1,\sigma_2}$ be the alphabet mapping of Definition 4.10. Let $m,\ell_1,\ell_2\in\mathbb Z_{\ge1}$ with $k\ell_1\le\ell_2$, let $W_1[1\,.\,.\,m]\in([0\,.\,.\,\sigma_1)^{\ell_1})^m$, and let $W_2[1\,.\,.\,m]$ be given by
--
--   $$W_2[j]=\mathrm{map}_{\sigma_1,\sigma_2}(W_1[j])\cdot 0^{\ell_2-k\ell_1}\qquad(j\in[1\,.\,.\,m]).$$
--
--   Consider any nonempty $X\in[0\,.\,.\,\sigma_1)^{\le\ell_1}$ and $r\in\mathbb Z_{\ge1}$. Write $X=X'\cdot a$ with $a\in[0\,.\,.\,\sigma_1)$, let $\mathrm{map}_{\sigma_1,\sigma_2}(a)=c_1\cdots c_k$, let $Y_0=\mathrm{map}_{\sigma_1,\sigma_2}(X')$, and $Y_t=Y_0\cdot c_1\cdots c_t$ for $t\in[1\,.\,.\,k]$. With the prefix queries of Definition 3.30 (where, for $X\neq\varepsilon$, $\text{prefix-contraction-mapping}_S(r,X)=\text{prefix-special-rank}_S(j,|X|-1)$ for $j=\text{prefix-select}_S(r,X)\ne\infty$, and $+\infty$ otherwise):
--
--   1. $\text{prefix-contraction-mapping}_{W_1}(r,X)=+\infty$ if and only if $\text{prefix-contraction-mapping}_{W_2}(r,Y_k)=+\infty$.
--   2. Suppose that $\text{prefix-contraction-mapping}_{W_1}(r,X)=s$, let $j=\text{prefix-select}_{W_1}(r,X)$, and let $r_t=\text{prefix-special-rank}_{W_2}(j,|Y_t|)$ for $t\in[0\,.\,.\,k]$. Then $r_k=r$, for every $t\in[1\,.\,.\,k]$
--   $$\text{prefix-contraction-mapping}_{W_2}(r_t,Y_t)=r_{t-1},$$
--   and moreover $r_0=s$.
--
--   Hence one prefix contraction mapping query over $[0\,.\,.\,\sigma_1)$ is answered by $k$ chained queries over $[0\,.\,.\,\sigma_2)$; this is the reduction used for Theorem 6.6.
--
--   **Formalization Note** Strings are lists of natural numbers with 1-based indices; $W_1\in([0\,.\,.\,\sigma_1)^{\ell_1})^m$ is `IsSeq σ₁ m ℓ₁ W₁`. The decomposition $X=X'\cdot a$ is a hypothesis `X = X' ++ [a]`. The queries are the published `prefixContrMap` (with `none` for $+\infty$), `prefixSelect` and `prefixSpecialRank`; $c_t$ is entry $t-1$ of `mapSym σ₁ σ₂ a`, and $k$ = `Nat.clog σ₂ σ₁`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 6.5, p.57 (PDF p.58)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays
import Definitions.hex_ec.hex_d2.Def_CentralStrQ_Supplement_PrefixQueries

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 6.5, p.57 (PDF p.58): "Let σ1, σ2 ∈ Z≥2 satisfy σ1 ≥ σ2, and denote k = ⌈log_{σ2} σ1⌉. Let m, ℓ1, ℓ2 ∈ Z≥1 satisfy kℓ1 ≤ ℓ2, and consider any sequence W1[1..m] ∈ ([0..σ1)^{ℓ1})^m. Let W2[1..m] be the sequence such that, for every j ∈ [1..m], it holds (see Definition 4.10): W2[j] = map_{σ1,σ2}(W1[j]) · 0^{ℓ2−kℓ1}. Consider any nonempty string X ∈ [0..σ1)^{≤ℓ1} and r ∈ Z≥1. Write X = X′·a, where X′ ∈ [0..σ1)* and a ∈ [0..σ1), and let c1, ..., ck ∈ [0..σ2) be the symbols satisfying map_{σ1,σ2}(a) = c1 ⋯ ck, and denote Y0 = map_{σ1,σ2}(X′). For every t ∈ [1..k], furthermore denote Yt = Y0 · c1 ⋯ ct. Then, the following claims hold (see Definition 3.30): 1. It holds prefix-contraction-mapping_{W1}(r, X) = +∞ ⟺ prefix-contraction-mapping_{W2}(r, Yk) = +∞. 2. Suppose that prefix-contraction-mapping_{W1}(r, X) = s. Denote j = prefix-select_{W1}(r, X) and, for every t ∈ [0..k], denote rt = prefix-special-rank_{W2}(j, |Yt|). Then, rk = r, and, for every t ∈ [1..k], it holds prefix-contraction-mapping_{W2}(rt, Yt) = r_{t−1}. Moreover, r0 = s."

**Formalization Note.** Strings are `List ℕ` with 1-based positions, `T ∈ [0..σ)^*` is `IsStr σ T`, `⌈log_{σ₂} σ₁⌉` is `Nat.clog σ₂ σ₁`. A sequence `W ∈ ([0..σ)^ℓ)^m` is `IsSeq σ m ℓ W` (1-based indices). `map_{σ₁,σ₂}` is the published `mapSym` (symbols) / `mapStr` (strings). The prefix queries are the published `prefixContrMap` (value `none` for `+∞`), `prefixSelect` and `prefixSpecialRank`. `X = X′·a` is a hypothesis `X = X' ++ [a]` on arbitrary `X'`, `a`; `Y_t = Y₀ ++ (c₁⋯c_k).take t`. -/
theorem lemma_6_5 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (m ℓ₁ ℓ₂ : ℕ) (hm : 1 ≤ m)
    (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂) (hkℓ : Nat.clog σ₂ σ₁ * ℓ₁ ≤ ℓ₂)
    (W₁ : List (List ℕ)) (hW₁ : IsSeq σ₁ m ℓ₁ W₁) (X : List ℕ) (hX : IsStr σ₁ X) (hXne : X ≠ [])
    (hXℓ : X.length ≤ ℓ₁) (r : ℕ) (hr : 1 ≤ r) (X' : List ℕ) (a : ℕ) (hXa : X = X' ++ [a]) :
    let k := Nat.clog σ₂ σ₁
    let W₂ := W₁.map fun x => mapStr σ₁ σ₂ x ++ List.replicate (ℓ₂ - k * ℓ₁) 0
    let cs := mapSym σ₁ σ₂ a
    let Y₀ := mapStr σ₁ σ₂ X'
    let Y : ℕ → List ℕ := fun t => Y₀ ++ cs.take t
    (prefixContrMap W₁ r X = none ↔ prefixContrMap W₂ r (Y k) = none) ∧
    ∀ s : ℕ, prefixContrMap W₁ r X = some s →
      let j := prefixSelect W₁ r X
      let rk : ℕ → ℕ := fun t => prefixSpecialRank W₂ j (Y t).length
      rk k = r ∧ (∀ t : ℕ, 1 ≤ t → t ≤ k → prefixContrMap W₂ (rk t) (Y t) = some (rk (t - 1))) ∧
      rk 0 = s := by sorry

end CentralStrQ.Supplement
