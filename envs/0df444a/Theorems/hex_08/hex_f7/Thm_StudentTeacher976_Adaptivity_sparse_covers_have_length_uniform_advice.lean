-- Prove2me | Theorems.hex_08.hex_f7.Thm_StudentTeacher976_Adaptivity_sparse_covers_have_length_uniform_advice
-- name    : StudentTeacher976.Adaptivity.sparse_covers_have_length_uniform_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:32:22.188465+00:00
-- url     : https://prove2.me/theorems/08f7fd3a-5a2b-5441-9286-8786d9d1a1e4
-- title:
--   Sparse covers give pure length-uniform advice decisions
-- statement:
--   Let $L$ be any binary language. Suppose lists $C_n$ of polynomially bounded cardinality cover its positive inputs at each length:
--
--   $$|C_n|\le c(n),\qquad x\in L\Longrightarrow x\in C_{|x|}.$$
--
--   The lists need not be computable, their entries need not all belong to $L$, and their original word lengths need not be bounded. Then one word function $D$ decides $L$ with length-uniform polynomial advice already in pure polynomial time, hence at every oracle level:
--
--   $$\exists D\ \forall i:\ D\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly},\qquad
--   \forall x:\ (D(x))_0=1\ \Longleftrightarrow\ x\in L.$$
--
--   A valid advice word consists of the positive members of $C_n$ having length exactly $n$. Its encoding has length at most $2c(n)(n+1)$. This is the finite-membership-table step used to store reference and exceptional inputs in the source's nonuniform decision argument.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, polynomial reference set Q and residual set U_k stored as length advice in Algorithm1. Derived finite-membership-table lemma, extended to arbitrary polynomial-count covers by retaining only positive words of the current length.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.sparse_covers_have_length_uniform_advice (L : Language) (C : ℕ → List Word) (c : Polynomial ℕ)
    (hcount : ∀ n,(C n).length≤c.eval n)
    (hcover : ∀ x,x∈L → x∈C x.length) :
    ∃ D : Word → Word, (∀ i : ℕ, AdviceComputations.InFPAdvice i D) ∧
      ∀ x, (D x).headD false=true ↔ x∈L := by sorry
