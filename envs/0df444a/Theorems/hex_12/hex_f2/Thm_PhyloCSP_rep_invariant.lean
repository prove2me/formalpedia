-- Prove2me | Theorems.hex_12.hex_f2.Thm_PhyloCSP_rep_invariant
-- name    : PhyloCSP.rep_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:39:35.822655+00:00
-- url     : https://prove2.me/theorems/12f23b14-fa60-57c4-8948-015eb2e20617
-- title:
--   Colors and states for jointly invariant orders (Theorem 9.5 and Lemma 9.6)
-- statement:
--   Let $(\Omega,\mathcal A,P)$ be a probability space and let $(<_j)_{j\ge1}$ be a sequence of random strict total orders on the leaf set $\mathbb Z$ of the Fraïssé limit $\mathcal F$. Assume the sequence is jointly $\mathrm{Aut}(\mathcal F)$-invariant: for every automorphism $g$, the sequence $(a,b)\mapsto (g a <_j g b)$ has the same joint law as $(<_j)_j$.
--
--   Then, after possibly enlarging the probability space to $(\Omega',P')$ with a measure-preserving projection $\pi:\Omega'\to\Omega$, there are:
--
--   1. random *colors* $U_x \in K=(\mathbb R\times\mathbb N)^{\mathbb N}$ for the leaves $x\in\mathbb Z$;
--   2. random *states* $R_v\in\{0,1\}^{\mathbb N\times\mathbb N}$ for the vertices $v$;
--   3. random probability distributions $\alpha$ on $K$ and $\nu$ on $\{0,1\}^{\mathbb N\times\mathbb N}$, with $\nu$ centrally symmetric (invariant under flipping all bits).
--
--   Conditionally on $(\alpha,\nu)$, the colors at distinct leaves are iid with law $\alpha$, the states at distinct branchpoints are iid with law $\nu$, and the two families are independent. Concretely, for distinct leaves $x_1,\dots,x_n$, distinct branchpoints $v_1,\dots,v_m$, measurable sets $A_i$, $B_k$ and a measurable set $W$ of parameter values,
--   $$
--   P'\bigl((\alpha,\nu)\in W,\ U_{x_i}\in A_i\ \forall i,\ R_{v_k}\in B_k\ \forall k\bigr)=\int_{\{(\alpha,\nu)\in W\}}\prod_{i=1}^n\alpha(A_i)\prod_{k=1}^m\nu(B_k)\,dP'.
--   $$
--   Moreover, almost surely every order is recovered from colors and states by the rule of Theorem 9.5: for distinct leaves $x,y$, we have $x<_j y$ iff $U_x(j) <_{\mathrm{lex}} U_y(j)$, or $U_x(j)=U_y(j)=(t,c)$ and the state bit $R_{x\wedge y}(j,c)$ says that the cone of $y$ comes first (the rule `ruleZ`).
--
--   This combines Theorem 9.5 (classification of one invariant order by ranks and convex orders on atomic classes) with Lemma 9.6 (joint conditional independence of the combined colors and states).
--
--   **Formalization Note** Conditional distributions are avoided by the joint-law identity above. Ranks take values in $[0,1]\subseteq\mathbb R$, and atom indices are natural numbers ($0$ for non-atoms). Cones at a branchpoint $(r,A)$ are named by whether they contain $r$.
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Theorem 9.5 (p.30) and Lemma 9.6 (p.31) with its proof (pp. 31-32)

import Mathlib
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF
import Definitions.hex_6a.hex_72.Def_PhyloCSP_ruleZ

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP

theorem rep_invariant {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lt : Ω → ℕ → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω j, IsStrictTotalOrder Z (fun a b => lt ω j a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω j a b => lt ω j (g a) (g b)) = P.map lt) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (π : Ω' → Ω), Measurable π ∧ P'.map π = P ∧
      ∃ (U : Ω' → Z → ℕ → ℝ × ℕ) (R : Ω' → Vtx → ℕ × ℕ → Bool)
        (α : Ω' → Measure (ℕ → ℝ × ℕ)) (ν : Ω' → Measure (ℕ × ℕ → Bool)),
        Measurable U ∧ Measurable R ∧ Measurable α ∧ Measurable ν ∧
        (∀ ω, IsProbabilityMeasure (α ω)) ∧ (∀ ω, IsProbabilityMeasure (ν ω)) ∧
        (∀ ω, (ν ω).map (fun s i => !s i) = ν ω) ∧
        (∀ (n m : ℕ) (x : Fin n ↪ Z) (v : Fin m ↪ Vtx),
          (∀ k, ∃ a b : Z, a ≠ b ∧ v k = leafJoin (zSet a) (zSet b)) →
          ∀ (A : Fin n → Set (ℕ → ℝ × ℕ)) (B : Fin m → Set (ℕ × ℕ → Bool)),
            (∀ i, MeasurableSet (A i)) → (∀ k, MeasurableSet (B k)) →
            ∀ W : Set (Measure (ℕ → ℝ × ℕ) × Measure (ℕ × ℕ → Bool)), MeasurableSet W →
              P' {ω | (α ω, ν ω) ∈ W ∧ (∀ i, U ω (x i) ∈ A i) ∧ ∀ k, R ω (v k) ∈ B k} =
                ∫⁻ ω in {ω | (α ω, ν ω) ∈ W}, (∏ i, α ω (A i)) * ∏ k, ν ω (B k) ∂P') ∧
        ∀ᵐ ω ∂P', ∀ (j : ℕ) (x y : Z), x ≠ y →
          (lt (π ω) j x y = true ↔ ruleZ (U ω) (R ω) j x y) := by sorry

end PhyloCSP
