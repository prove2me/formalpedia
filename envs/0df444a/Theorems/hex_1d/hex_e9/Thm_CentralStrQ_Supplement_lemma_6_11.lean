-- Prove2me | Theorems.hex_1d.hex_e9.Thm_CentralStrQ_Supplement_lemma_6_11
-- name    : CentralStrQ.Supplement.lemma_6_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:28.166585+00:00
-- url     : https://prove2.me/theorems/1de91946-97ed-58d1-86db-088a54102ac0
-- title:
--   Lemma 6.11 — the BWT over $[0\,.\,.\,\sigma_1)$ from $k$ BWTs over $[0\,.\,.\,\sigma_2)$
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_2\le\sigma_1$, and let $T\in[0\,.\,.\,\sigma_1)^+$ with $n=|T|$. Denote $k=\lceil\log_{\sigma_2}\sigma_1\rceil$, $c=\sigma_2-1$, $\delta=2k+3$ and $\gamma=\delta+1=2k+4$. For $a\in[0\,.\,.\,\sigma_1)$ let $\mathrm{map}_{\sigma_1,\sigma_2}(a)=d_1(a)\cdots d_k(a)$ be its $k$-digit base-$\sigma_2$ representation (Definition 4.10), and let $\mathrm{extmap}_{\sigma_1,\sigma_2}(a)=c^{k+1}\cdot0\cdot\mathrm{map}_{\sigma_1,\sigma_2}(a)\cdot0$ be its extended mapping (Definition 4.21). For $t\in[1\,.\,.\,k]$ let
--
--   $$F_t(a)=\mathrm{extmap}_{\sigma_1,\sigma_2}(a)\cdot d_t(a),\qquad T_t=\bigodot_{j=1}^{n}F_t(T[j])\in[0\,.\,.\,\sigma_2)^{\gamma n},$$
--
--   let $f(p)=(p-1)\gamma+1$ be the starting position of the $p$-th block in every $T_t$, and let
--
--   $$g_t=\bigl|\{j\in[1\,.\,.\,n): d_t(T[j])=c\}\bigr|,\qquad \alpha_t=\delta n-g_t.$$
--
--   Then $\alpha_t\in[0\,.\,.\,\delta n]$ and $|T_t|=\gamma n$ for every $t\in[1\,.\,.\,k]$, and:
--
--   1. For every $t\in[1\,.\,.\,k]$, exactly $g_t$ suffixes of $T_t$ starting outside the positions $f(1),\dots,f(n)$ are larger than all suffixes starting at these positions, and every other such suffix is smaller than all of them. Consequently $\alpha_t$ is the number of suffixes of $T_t$ that precede all suffixes starting at $f(1),\dots,f(n)$, and for every $i\in[1\,.\,.\,n]$
--   $$\mathrm{SA}_{T_t}[\alpha_t+i]=f(\mathrm{SA}_T[i]).$$
--   2. For every $i\in[1\,.\,.\,n]$,
--   $$\mathrm{BWT}_T[i]=\sum_{t=1}^{k}\mathrm{BWT}_{T_t}[\alpha_t+i]\,\sigma_2^{\,k-t}.$$
--
--   Thus a BWT query on a text over the large alphabet $[0\,.\,.\,\sigma_1)$ is answered by $k$ BWT queries on texts over $[0\,.\,.\,\sigma_2)$, one per base-$\sigma_2$ digit; this is the alphabet reduction for BWT queries (Proposition 6.12, Theorem 6.14).
--
--   **Formalization Note** Strings are lists of natural numbers with 1-based positions; $T\in[0\,.\,.\,\sigma_1)^+$ is `T ≠ []` and `IsStr σ₁ T`. $\mathrm{map}$ and $\mathrm{extmap}$ on symbols are the published `mapSym` and `extmapSym`, with $d_t(a)$ entry $t-1$ of `mapSym σ₁ σ₂ a`; $\mathrm{SA}$ and $\mathrm{BWT}$ are the published arrays (Definitions 3.11, 3.15). The numbers of suffixes in claim 1 are cardinalities (`Set.ncard`) of sets of starting positions in $[1\,.\,.\,|T_t|]$, and $\delta n-g_t$ is natural-number subtraction (never truncated).
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 6.11, p.62 (PDF p.63)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 6.11, p.62 (PDF p.63): "Let σ1, σ2 ∈ Z≥2 satisfy σ2 ≤ σ1, and let T ∈ [0..σ1)+. Denote n = |T|, k = ⌈log_{σ2} σ1⌉, c = σ2 − 1, δ = 2k + 3, and γ = δ + 1 = 2k + 4. For every a ∈ [0..σ1), let d1(a), ..., dk(a) be the symbols satisfying map_{σ1,σ2}(a) = d1(a) ⋯ dk(a) (Definition 4.10). For every t ∈ [1..k] and a ∈ [0..σ1), denote Ft(a) = extmap_{σ1,σ2}(a) · dt(a) (Definition 4.21). For every t ∈ [1..k], let Tt = ⨀_{j=1}^n Ft(T[j]). For every p ∈ [1..n], denote f(p) = (p − 1)γ + 1. Thus, f(p) is the starting position of the block Ft(T[p]) in every Tt. For every t ∈ [1..k], furthermore denote gt = |{j ∈ [1..n) : dt(T[j]) = c}| and αt = |Tt| − n − gt = δn − gt. Thus, gt is the number of suffixes starting at an appended symbol c that is followed by another block. Then, αt ∈ [0..δn] and |Tt| = γn for every t ∈ [1..k], and the following claims hold: 1. For every t ∈ [1..k], precisely gt suffixes of Tt starting outside the positions f(1), ..., f(n) are larger than all suffixes starting at these positions, and every other such suffix is smaller than all of them. Consequently, αt is the number of suffixes preceding all suffixes starting at f(1), ..., f(n), and, for every i ∈ [1..n], it holds SA_{Tt}[αt + i] = f(SA_T[i]). 2. For every i ∈ [1..n], it holds BWT_T[i] = Σ_{t=1}^k BWT_{Tt}[αt + i] σ2^{k−t} (see Definition 3.15)."

**Formalization Note.** Strings are `List ℕ` with 1-based positions, `T ∈ [0..σ)^*` is `IsStr σ T`, `⌈log_{σ₂} σ₁⌉` is `Nat.clog σ₂ σ₁`. `map_{σ₁,σ₂}` and `extmap_{σ₁,σ₂}` (on symbols) are the published `mapSym` and `extmapSym`; `d_t(a)` is entry `t − 1` of `mapSym σ₁ σ₂ a`. `SA` and `BWT` are the published arrays. The counts in claim 1 are `Set.ncard` of the described sets of starting positions `q ∈ [1..|T_t|]`; "outside the positions f(1), ..., f(n)" is `q ∉ f '' [1..n]`. -/
theorem lemma_6_11 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (T : List ℕ) (hne : T ≠ [])
    (hT : IsStr σ₁ T) :
    let n := T.length
    let k := Nat.clog σ₂ σ₁
    let c := σ₂ - 1
    let δ := 2 * k + 3
    let γ := δ + 1
    let d : ℕ → ℕ → ℕ := fun t a => (mapSym σ₁ σ₂ a).getD (t - 1) 0
    let F : ℕ → ℕ → List ℕ := fun t a => extmapSym σ₁ σ₂ a ++ [d t a]
    let TT : ℕ → List ℕ := fun t => T.flatMap (F t)
    let f : ℕ → ℕ := fun p => (p - 1) * γ + 1
    let g : ℕ → ℕ := fun t => ((Finset.Ico 1 n).filter fun j => d t (T.getD (j - 1) 0) = c).card
    let α : ℕ → ℕ := fun t => δ * n - g t
    (∀ t : ℕ, 1 ≤ t → t ≤ k → α t ≤ δ * n ∧ (TT t).length = γ * n) ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ k →
      {q : ℕ | q ∈ Finset.Icc 1 (TT t).length \ (Finset.Icc 1 n).image f ∧
          ∀ p ∈ Finset.Icc 1 n, suffix (TT t) (f p) < suffix (TT t) q}.ncard = g t ∧
      (∀ q ∈ Finset.Icc 1 (TT t).length \ (Finset.Icc 1 n).image f,
          (∀ p ∈ Finset.Icc 1 n, suffix (TT t) (f p) < suffix (TT t) q) ∨
          (∀ p ∈ Finset.Icc 1 n, suffix (TT t) q < suffix (TT t) (f p))) ∧
      {q : ℕ | q ∈ Finset.Icc 1 (TT t).length ∧
          ∀ p ∈ Finset.Icc 1 n, suffix (TT t) q < suffix (TT t) (f p)}.ncard = α t ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n → SA (TT t) (α t + i) = f (SA T i)) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ n →
      BWT T i = ∑ t ∈ Finset.Icc 1 k, BWT (TT t) (α t + i) * σ₂ ^ (k - t)) := by sorry

end CentralStrQ.Supplement
