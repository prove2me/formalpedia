-- Prove2me | Theorems.hex_02.hex_33.Thm_CentralStrQ_Supplement_lemma_4_40
-- name    : CentralStrQ.Supplement.lemma_4_40
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:39:29.608131+00:00
-- url     : https://prove2.me/theorems/023351e1-cb5d-5a52-8ed9-e611e0aa34d1
-- title:
--   Lemma 4.40 — SA at nonperiodic positions by prefix selection on $A_{\mathrm{str}}$
-- statement:
--   Let $T\in\Sigma^n$ be a text whose last symbol $T[n]$ does not occur in $T[1\,.\,.\,n)$, let $\tau\in[1\,.\,.\,\lfloor n/2\rfloor]$, and let $\mathsf S$ be a $\tau$-synchronizing set of $T$ (Definition 3.40), with $\tau$-periodic positions $\mathsf R(\tau,T)$ (Definition 3.38) and distinguishing prefixes $\mathcal D(\tau,T,\mathsf S)$ (Definition 4.33). Denote $n_{\mathsf S}=|\mathsf S|$ and $(s_h)_{h\in[1\,.\,.\,n_{\mathsf S}]}=\mathrm{LexSorted}(\mathsf S,T)$, the elements of $\mathsf S$ in the lexicographic order of their suffixes. Define the arrays
--   $$A_{\mathsf S}[h]=s_h,\qquad A_{\mathrm{str}}[h]=\overline{X_h},\quad X_h=T^\infty[s_h-\tau\,.\,.\,s_h+2\tau),$$
--   where $\overline Y$ denotes the reversal of $Y$ and $T^\infty$ the infinite power of $T$.
--
--   Let $i\in[1\,.\,.\,n]$ be such that $\mathrm{SA}_T[i]\in[1\,.\,.\,n-3\tau+2]\setminus\mathsf R(\tau,T)$, let $D$ be the unique string of $\mathcal D(\tau,T,\mathsf S)$ that is a prefix of $T[\mathrm{SA}_T[i]\,.\,.\,n]$, and put $b=\mathrm{RangeBeg}(D,T)$ and $\delta_{\mathrm{text}}=|D|-2\tau$. Then
--   $$1\le i-b\le\text{prefix-rank}_{A_{\mathrm{str}}}(n_{\mathsf S},\overline D)\quad\text{and}\quad \mathrm{SA}_T[i]=A_{\mathsf S}\big[\text{prefix-select}_{A_{\mathrm{str}}}(i-b,\overline D)\big]-\delta_{\mathrm{text}}.$$
--
--   This is the reduction of suffix-array access at nonperiodic positions to a single prefix-select query on the reversed contexts of the synchronizing positions.
--
--   **Formalization Note** Strings are lists of natural numbers with 1-based positions. The overlines (reversals), lost in the text layer of the manuscript, are restored as on the rendered page. "The unique $D$" is taken as the hypotheses $D\in\mathcal D(\tau,T,\mathsf S)$ and "$D$ is a prefix of $T[\mathrm{SA}_T[i]\,.\,.\,n]$" (uniqueness is Lemma 4.36). All notions are the published platform definitions.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 4.40, pp.32-33 (PDF pp.33-34), citing [KK23]

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_76.hex_46.Def_CentralStrQ_Supp7_SyncStrings

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 4.40, pp.32–33 (PDF pp.33–34), citing [KK23]: "Let T ∈ Σⁿ, τ ∈ [1..⌊n/2⌋], and assume that T[n] does not occur in T[1..n). Let S be a τ-synchronizing set of T (Definition 3.40). Denote n_S = |S| and (s_i)_{i∈[1..n_S]} = LexSorted(S, T) (Definition 3.14). Let A_S[1..n_S] and A_str[1..n_S] be defined by A_S[i] = s_i, A_str[i] = X̄_i, where X_i = T^∞[s_i − τ..s_i + 2τ). Let i ∈ [1..n] be such that SA_T[i] ∈ [1..n − 3τ + 2] \ R(τ, T). Let D be the unique string in D(τ, T, S) (Definition 4.33) that is a prefix of T[SA_T[i]..n]. Denote b = RangeBeg(D, T) (Definition 3.1) and δ_text = |D| − 2τ. Then, it holds 1 ≤ i − b ≤ prefix-rank_{A_str}(n_S, D̄), and furthermore SA_T[i] = A_S[prefix-select_{A_str}(i − b, D̄)] − δ_text."

**Formalization Note.** Strings are `List ℕ`. "`T[n]` does not occur in `T[1..n)`" is `∀ j ∈ [1..n), T[j] ≠ T[n]`. `LexSorted(S, T)` and `s_i = A_S[i]` are the published `lexSorted`, `sAt`; `A_str` is the published `syncStrings` (`A_str[i] = rev(T^∞[s_i − τ..s_i + 2τ))`); the text layer of the manuscript drops the overlines (reversals), which are restored as on the rendered page, so `D̄` is `D.reverse`. "The unique string D ∈ D(τ, T, S) that is a prefix of …" is taken as the hypotheses `D ∈ D(τ, T, S)` and `D` is a prefix of `T[SA_T[i]..n]` (uniqueness is Lemma 4.36). `RangeBeg`, `SA`, prefix rank and prefix select are the published `rangeBeg`, `SA`, `prefixRank`, `prefixSelect` (Definitions 3.1, 3.11, 3.30). Strings are lists with 1-based positions (`T[j]` is entry `j − 1`), `n = |T|`; `factor T i j = T[i..j)`, `suffix T j = T[j..n]`. `IsSyncSet τ T S` is the published τ-synchronizing set predicate (Definition 3.40; it includes the standing assumptions `n ≥ 2` and `τ ∈ [1..⌊n/2⌋]`), `R(τ, T)` is `periodicPositions τ T` (Definition 3.38), `per` is the smallest period, and `D(τ, T, S)`, `succ_S` are the published `distPrefixes`, `succSet` (definition `CentralStrQ_Supp7_SyncStrings`, Definitions 4.32 and 4.33). “P is τ-nonperiodic” (Definition 3.39) is the negation of `3τ − 1 ≤ |P| ∧ 3·per(P[1..3τ−1]) ≤ τ`. -/
theorem lemma_4_40 (T : List ℕ) (τ : ℕ) (hτ : τ ∈ Finset.Icc 1 (T.length / 2))
    (huniq : ∀ j ∈ Finset.Ico 1 T.length, T[j - 1]? ≠ T[T.length - 1]?) (S : Finset ℕ)
    (hS : IsSyncSet τ T S) :
    let nS := S.card
    let Astr := syncStrings τ T S
    ∀ i ∈ Finset.Icc 1 T.length,
      SA T i ∈ Finset.Icc 1 (T.length + 2 - 3 * τ) \ periodicPositions τ T →
      ∀ D ∈ distPrefixes τ T S, D <+: suffix T (SA T i) →
        let b := rangeBeg D T
        (1 ≤ i - b ∧ i - b ≤ prefixRank Astr nS D.reverse) ∧
          SA T i = sAt T S (prefixSelect Astr (i - b) D.reverse) - (D.length - 2 * τ) := by sorry

end CentralStrQ.Supplement
