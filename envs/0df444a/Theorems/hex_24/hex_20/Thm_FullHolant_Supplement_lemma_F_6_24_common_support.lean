-- Prove2me | Theorems.hex_24.hex_20.Thm_FullHolant_Supplement_lemma_F_6_24_common_support
-- name    : FullHolant.Supplement.lemma_F_6_24_common_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:17:47.295103+00:00
-- url     : https://prove2.me/theorems/24204bbd-333f-5e45-9077-eda2de725c9d
-- title:
--   Lemma F.6.24 (core) — phase contractions with equal-size subgroup supports share one support
-- statement:
--   Let $G$ be a finite abelian group, let $A,B:G\to\mathbb C$, and consider the pencil $q_s=A-sB$. Let $\Phi\subseteq\mathbb C$ be a set of phases containing three distinct elements, and let $k\in\mathbb N$. Assume that the support of every nonzero member $q_s$, $s\in\Phi$, is a subgroup $H_s\le G$ with $|H_s|=k$. Then one of the following holds:
--
--   1. every member $q_s$, $s\in\Phi$, vanishes identically; or
--   2. at most one phase in $\Phi$ gives a zero member, and there is a single subgroup $H\le G$ with
--   $$\mathrm{supp}(q_s)=H\qquad\text{for every }s\in\Phi\text{ with }q_s\ne0.$$
--
--   In Lemma F.6.24, $q_s=\partial^{K_+(s)}_{ij}\tilde f$ are the phase contractions of Equation (F.26), $G=\mathbb F_2^{[n]\setminus\{i,j\}}$, and the supports are matching cosets $C(M,0)$ of Equation (F.27), which are subgroups of size $2^{(n-2)/2}$. The lemma then gives the phase-independent matching $M_{ij}$.
--
--   **Formalization Note.** Supports are sets $\{y : q_s(y)\ne0\}$ compared with the carrier of an `AddSubgroup`, and sizes are `Nat.card`. Only the subgroup structure and the common size of the supports are used, not their description by matchings.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.24 (Phase-independent matching) and its proof ('If A − sB and A − tB vanish at distinct phases, then A = B = 0, so the first alternative holds. Otherwise at most one phase gives a zero contraction. Any two distinct nonzero contractions satisfy supp(A) ∪ supp(B) = supp(A − sB) ∪ supp(A − tB) (F.28) ... If no contraction vanishes, choose three phases. By Equation (F.28), the third matching coset lies in the union of the first two. A vector space contained in U ∪ V lies in one of them ..., and all matching cosets have the same dimension. Thus the third coset equals one of the first two. Two phases with one coset and a third with another would make a string in the latter difference vanish at two phases, contradicting the affine-pencil identity. Hence all cosets coincide. If A − s_0B = 0, then every other contraction is (s_0 − s)B, and the conclusion is immediate.'), pp.F-47–F-48 (PDF pp.65–66).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_24_common_support {G : Type} [AddCommGroup G] [Finite G] (A B : G → ℂ) (Φ : Set ℂ)
    (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₃ : s₃ ∈ Φ)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃) (k : ℕ)
    (hsupp : ∀ s ∈ Φ, (∃ y, A y - s * B y ≠ 0) →
      ∃ H : AddSubgroup G, {y | A y - s * B y ≠ 0} = (H : Set G) ∧ Nat.card H = k) :
    (∀ s ∈ Φ, ∀ y, A y - s * B y = 0) ∨
    ((∀ s ∈ Φ, ∀ t ∈ Φ, s ≠ t → (∀ y, A y - s * B y = 0) → ∃ y, A y - t * B y ≠ 0) ∧
      ∃ H : AddSubgroup G, ∀ s ∈ Φ, (∃ y, A y - s * B y ≠ 0) →
        {y | A y - s * B y ≠ 0} = (H : Set G)) := by sorry

end FullHolant.Supplement
