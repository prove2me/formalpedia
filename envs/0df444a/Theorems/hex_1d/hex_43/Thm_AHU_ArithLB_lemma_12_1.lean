-- Prove2me | Theorems.hex_1d.hex_43.Thm_AHU_ArithLB_lemma_12_1
-- name    : AHU.ArithLB.lemma_12_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:57:08.46213+00:00
-- url     : https://prove2.me/theorems/1d43b186-275a-5f9a-8cc3-0479b09c95f9
-- title:
--   Lemma 12.1 — independence modulo $F^m$ survives the shift $v_i\mapsto v_i+b_iv_1$ with the loss of one vector
-- statement:
--   Let $F$ be a field and $v_1,\dots,v_k$ ($k\ge1$) $m$-vectors with components in $F[a_1,\dots,a_n]$. Suppose some $q$ of them are linearly independent modulo $F^m$. Then for any $b_2,\dots,b_k\in F$, among the vectors $v_i'=v_i+b_iv_1$, $2\le i\le k$, there are $q-1$ that are linearly independent modulo $F^m$.
--
--   Differences from the source:
--   - encoding: indices $1,\dots,k$ with $v_1$ distinguished → `Fin k` with $v_1$ = index $0$; $b$ is a function on all indices whose value at $0$ is unused; reason: Lean convention; same instances.
--   - encoding: "a subset of $q$ (resp. $q-1$) vectors" → a set of $q$ (resp. $q-1$) indices on which the family is independent modulo $F^m$; $q-1$ is natural-number subtraction; reason: independent vectors are distinct, so index sets and vector sets agree; at $q=0$ the source's "$q-1$" is meaningless and the Lean conclusion is the empty set.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 12.1, p. 435

import Mathlib
import Definitions.hex_3d.hex_98.Def_AHU_ArithLB_LinIndepModConst

open MvPolynomial

namespace AHU.ArithLB

/-- **Lemma 12.1** (Aho–Hopcroft–Ullman 1974, p. 435). Let `v_1, …, v_k` (`k ≥ 1`) be
`m`-vectors with components from `F[a_1, …, a_n]`. If some `q` of them are linearly independent
modulo `F^m`, then for any `b_2, …, b_k ∈ F` the vectors `v'_i = v_i + b_i v_1`, `2 ≤ i ≤ k`,
contain `q − 1` vectors linearly independent modulo `F^m`.

Indices are 0-based: `v_1` is `v ⟨0, hk⟩`, and `b ⟨0, hk⟩` is unused. -/
theorem lemma_12_1 {F : Type*} [Field F] {n m k q : ℕ} (hk : 0 < k)
    (v : Fin k → Fin m → MvPolynomial (Fin n) F)
    (hq : ∃ S : Finset (Fin k), S.card = q ∧ LinIndepModConst (fun i : S => v i))
    (b : Fin k → F) :
    ∃ T : Finset (Fin k), (⟨0, hk⟩ : Fin k) ∉ T ∧ T.card = q - 1 ∧
      LinIndepModConst (fun i : T => fun j => v i j + C (b i) * v ⟨0, hk⟩ j) := by sorry
