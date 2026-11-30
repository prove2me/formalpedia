-- Prove2me | Theorems.hex_17.hex_8c.Thm_RecoveryStorage3SUM_Tradeoff_unmarked_light
-- name    : RecoveryStorage3SUM.Tradeoff.unmarked_light
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:32.41815+00:00
-- url     : https://prove2.me/theorems/178cbaf6-d1d9-4246-a26b-f447fdc4d7b7
-- title:
--   Section 4.1: after success every unmarked value is light, $\mathrm{count}(s)<T$
-- statement:
--   Unmarked values are light after a successful preprocessing, from Section 4.1, p.10.
--
--   Let $A,B,C^\star\subseteq\mathbb Z$ be finite and let $T\in\mathbb N$. Suppose every heavy value is marked: for all $s\in\mathbb Z$,
--
--   $$\bigl|\{a\in A:\ s-a\in B\}\bigr|\ge T\ \Longrightarrow\ s\in C^\star .$$
--
--   Then every unmarked value $s\notin C^\star$ satisfies
--
--   $$\mathrm{count}(s)=\bigl|\{(a,b)\in A\times B:\ a+b=s\}\bigr|=\bigl|\{a\in A:\ s-a\in B\}\bigr|<T .$$
--
--   With $T=n^\delta\log^2n$, the hypothesis holds after a successful preprocessing (Lemma 4.1 and line 2 of Algorithm 1). The conclusion is the sentence 'after a successful preprocessing every unmarked value is light, that is, $\mathrm{count}(s)<n^\delta\log^2n$ for every unmarked value $s$', which is used in Lemmas 4.3 and 4.6.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1 ('after a successful preprocessing every unmarked value is light, that is, count(s) < n^delta log^2 n for every unmarked value s'), p.10; Algorithm 1 line 2, p.7

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 4.1, p.10 ("after a successful preprocessing every unmarked value is light, that
is, `count(s) < n^δ log² n` for every unmarked value `s`"): if every value with
`count(s) ≥ T` is marked, then for an unmarked `s` the number of pairs `(a,b) ∈ A × B` with
`a + b = s` equals `count(s) = |{a ∈ A : s - a ∈ B}|` and is `< T`. -/
theorem unmarked_light (A B Cstar : Finset ℤ) (T : ℕ)
    (hheavy : ∀ s : ℤ, T ≤ (A.filter (fun a => s - a ∈ B)).card → s ∈ Cstar) (s : ℤ)
    (hs : s ∉ Cstar) :
    ((A ×ˢ B).filter (fun x => x.1 + x.2 = s)).card = (A.filter (fun a => s - a ∈ B)).card ∧
      ((A ×ˢ B).filter (fun x => x.1 + x.2 = s)).card < T := by sorry

end RecoveryStorage3SUM.Tradeoff
