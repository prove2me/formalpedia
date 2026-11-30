-- Prove2me | Theorems.hex_08.hex_2b.Thm_CentralStrQ_Supplement_lemma_4_35
-- name    : CentralStrQ.Supplement.lemma_4_35
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:39:28.434076+00:00
-- url     : https://prove2.me/theorems/082b3354-0e21-54fd-bc32-b7ed566de818
-- title:
--   Lemma 4.35 — distinguishing prefixes are short and prefix-free
-- statement:
--   Let $T\in\Sigma^n$ with $n\ge2$, let $\tau\in[1\,.\,.\,\lfloor n/2\rfloor]$, and let $\mathsf S$ be a $\tau$-synchronizing set of $T$ (Definition 3.40): $\mathsf S\subseteq[1\,.\,.\,n-2\tau+1]$, membership of a position in $\mathsf S$ depends only on the length-$2\tau$ factor starting there (consistency), and for every $i\in[1\,.\,.\,n-3\tau+2]$ the window $[i\,.\,.\,i+\tau)$ avoids $\mathsf S$ exactly when $i\in\mathsf R(\tau,T)$, the set of positions $i$ with $\mathrm{per}(T[i\,.\,.\,i+3\tau-1))\le\tau/3$ (density). For $j\in[1\,.\,.\,n-3\tau+2]\setminus\mathsf R(\tau,T)$, the distinguishing prefix of the suffix at $j$ is $\mathrm{DistPrefix}(j,\tau,T,\mathsf S)=T[j\,.\,.\,\mathrm{succ}_{\mathsf S}(j)+2\tau)$, where $\mathrm{succ}_{\mathsf S}(j)=\min\{s\in\mathsf S: s\ge j\}$, and $\mathcal D(\tau,T,\mathsf S)$ is the set of all these strings (Definition 4.33).
--
--   Then:
--
--   1. every $D\in\mathcal D(\tau,T,\mathsf S)$ has length at most $3\tau-1$, that is, $\mathcal D(\tau,T,\mathsf S)\subseteq\Sigma^{\le 3\tau-1}$;
--   2. $\mathcal D(\tau,T,\mathsf S)$ is prefix-free: for $D,D'\in\mathcal D(\tau,T,\mathsf S)$ with $D\ne D'$, the string $D$ is not a prefix of $D'$.
--
--   Together with Lemma 4.36, this makes the distinguishing prefixes a prefix code that identifies, for every nonperiodic suffix, the synchronizing position governing its lexicographic rank; it underlies the lookup structure of Proposition 4.38 and the suffix-array reductions of Lemmas 4.39 and 4.40.
--
--   **Formalization Note** The alphabet is any linearly ordered type; positions are 1-based. Distinguishing prefixes and successors are those of the published definition `CentralStrQ_Supp7_SyncStrings`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 4.35, p.31 (PDF p.32), citing [KK19, KK23]

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_76.hex_46.Def_CentralStrQ_Supp7_SyncStrings

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 4.35, p.31 (PDF p.32), citing [KK19, KK23]: "Let n ∈ ℤ≥2 and T ∈ Σⁿ. For τ ∈ [1..⌊n/2⌋], let S be a τ-synchronizing set of T (Definition 3.40). Then: 1. It holds D(τ, T, S) ⊆ Σ^{≤3τ−1} (Definition 4.33). 2. D(τ, T, S) is prefix-free, i.e., for D, D′ ∈ D(τ, T, S), D ≠ D′ implies that D is not a prefix of D′."

**Formalization Note.** The alphabet Σ is any linearly ordered type. Strings are lists with 1-based positions (`T[j]` is entry `j − 1`), `n = |T|`; `factor T i j = T[i..j)`, `suffix T j = T[j..n]`. `IsSyncSet τ T S` is the published τ-synchronizing set predicate (Definition 3.40; it includes the standing assumptions `n ≥ 2` and `τ ∈ [1..⌊n/2⌋]`), `R(τ, T)` is `periodicPositions τ T` (Definition 3.38), `per` is the smallest period, and `D(τ, T, S)`, `succ_S` are the published `distPrefixes`, `succSet` (definition `CentralStrQ_Supp7_SyncStrings`, Definitions 4.32 and 4.33). “P is τ-nonperiodic” (Definition 3.39) is the negation of `3τ − 1 ≤ |P| ∧ 3·per(P[1..3τ−1]) ≤ τ`. -/
theorem lemma_4_35 {α : Type} [LinearOrder α] (T : List α) (τ : ℕ) (S : Finset ℕ)
    (hS : IsSyncSet τ T S) :
    (∀ D ∈ distPrefixes τ T S, D.length ≤ 3 * τ - 1) ∧
      ∀ D ∈ distPrefixes τ T S, ∀ D' ∈ distPrefixes τ T S, D ≠ D' → ¬ D <+: D' := by sorry

end CentralStrQ.Supplement
