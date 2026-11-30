-- Prove2me | Theorems.hex_31.hex_71.Thm_FoundationsML_ModelSelection_measurable_functions_not_countable_union_finite_vc
-- name    : FoundationsML.ModelSelection.measurable_functions_not_countable_union_finite_vc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:12:10.69574+00:00
-- url     : https://prove2.me/theorems/3171ecb1-5dfe-5ccb-9695-1c86af178ac5
-- title:
--   All measurable classifiers are not a countable union of finite-VC-dimension classes
-- statement:
--   The family of all measurable classifiers is not a countable union of hypothesis sets of finite VC-dimension (Section 4.3).
--
--   Let $\mathcal X$ be an infinite measurable space in which singletons are measurable (e.g. $\mathbb R$ or $\mathbb N$). Let $(H_k)_{k\ge0}$ be a countable family of sets of functions $\mathcal X\to\mathbb R$, each of finite VC-dimension. That is, for each $k$ there is $d_k\in\mathbb N$ such that no finite set $A\subseteq\mathcal X$ with more than $d_k$ points is shattered by $H_k$: some labeling $B\subseteq A$ (positive points) is realized by no $h\in H_k$, meaning every $h\in H_k$ has some $x\in A$ with $h(x)=1$ iff $x\notin B$. Then there exists a measurable function $f:\mathcal X\to\{-1,+1\}$ such that
--   $$f\notin\bigcup_{k}H_k.$$
--   Consequently, the family of all measurable binary classifiers cannot be written as $\bigcup_kH_k$ with each $H_k$ of finite VC-dimension.
--
--   Section 4.3 lists this as the first drawback of SRM: the decomposability of $H$ into countably many hypothesis sets, each with a converging Rademacher complexity, is a strong assumption. As an example, the family of all measurable functions cannot be written as a union of countably many hypothesis sets with finite VC-dimension.
--
--   **Formalization Note** Finite VC-dimension of $H_k$ is expressed directly by the non-shattering condition with bound $d_k$; labels are $\{-1,+1\}$ with "positive" meaning $h(x)=1$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, discussion of the drawbacks of SRM (p. 68)

import Mathlib

namespace FoundationsML.ModelSelection

/-- SRM's decomposability assumption is restrictive (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, Section 4.3, p. 68): on an infinite measurable space with
measurable singletons, for any countable family `(H_k)` of hypothesis sets each of finite
VC-dimension (every finite set of more than `d_k` points is not shattered), some measurable
`{−1,+1}`-valued function lies in none of the `H_k`. Hence the family of all measurable
classifiers is not a countable union of sets of finite VC-dimension. -/
theorem measurable_functions_not_countable_union_finite_vc {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Infinite X]
    (H : ℕ → Set (X → ℝ))
    (hfin : ∀ k, ∃ d : ℕ, ∀ A : Finset X, d < A.card →
      ∃ B ⊆ A, ∀ h ∈ H k, ∃ x ∈ A, ¬ (h x = 1 ↔ x ∈ B)) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧ ∀ k, f ∉ H k := by sorry

end FoundationsML.ModelSelection
