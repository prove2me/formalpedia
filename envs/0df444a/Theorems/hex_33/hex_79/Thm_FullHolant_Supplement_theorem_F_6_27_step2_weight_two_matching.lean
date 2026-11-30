-- Prove2me | Theorems.hex_33.hex_79.Thm_FullHolant_Supplement_theorem_F_6_27_step2_weight_two_matching
-- name    : FullHolant.Supplement.theorem_F_6_27_step2_weight_two_matching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:07:06.357506+00:00
-- url     : https://prove2.me/theorems/3379ba28-3058-50f3-b9ea-7f91ca81623a
-- title:
--   Theorem F.6.27, Step 2 — the weight-two support graph $W_f=\{pq : a_{pq}\neq0\}$ is a matching
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$ with $n\ge5$, and let $\Phi\subseteq\mathbb C$ be a set of phases containing three distinct elements. For distinct variables $i,j$, a phase $s$ and a string $x$, write the phase contraction (Equation (F.26)) as
--   $$c^{s}_{ij}(x)=F(x_{i,j\leftarrow0})-s\,F(x_{i,j\leftarrow1}),$$
--   where $x_{i,j\leftarrow b}$ sets both coordinates $i,j$ to $b$. Write $a_S=F(\mathbf 1_S)$. Assume:
--
--   1. **(Lemma F.6.24)** for every pair $i\ne j$, there is a map $\sigma$ without fixed points on the residual variables $[n]\setminus\{i,j\}$ (the common matching) such that every nonzero contraction $c^{s}_{ij}$, $s\in\Phi$, has support exactly the matching coset $\{x : x_a=x_{\sigma(a)}\text{ for every }a\notin\{i,j\}\}$;
--   2. **(Step 1)** the constant coefficient is nonzero, $a_\emptyset\neq0$.
--
--   Then the graph
--   $$W_f=\bigl\{\{p,q\} : a_{pq}\neq0\bigr\}$$
--   is a matching: there are no distinct $p,q,r$ with $a_{pq}\ne0$ and $a_{pr}\ne0$.
--
--   This is the first half of Step 2 of the proof of Theorem F.6.27. Afterwards every $W_f$-edge is shown to be a global equality constraint (Equation (F.30)), and $W_f$ to be perfect, which identifies $\tilde f$ with a logical coefficient tensor on the matching.
--
--   **Formalization Note.** $F$ stands for the Walsh tensor $\tilde f$. Strings on the residual variables are represented by full strings $x\in\{0,1\}^n$ whose coordinates $i,j$ are overwritten. The paper normalizes $a_\emptyset=1$; only $a_\emptyset\ne0$ is used here. The matching hypothesis needs only that $\sigma$ has no fixed points among the residual variables.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, Step 2 ('For deleted i, j and a disjoint edge pq ∈ W_f, the coefficients 1 − s a_ij and a_pq − s a_ijpq exclude at most one phase each. Thus some contraction contains e_p + e_q, and its common support matching contains pq. Deleting two variables outside any two adjacent W_f-edges would put both edges in one matching, so W_f is a matching.'), p.F-49 (PDF p.67); contraction formula (F.26), matching cosets (F.27) and Lemma F.6.24, p.F-47 (PDF p.65).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem theorem_F_6_27_step2_weight_two_matching {n : ℕ} (hn : 5 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₃ : s₃ ∈ Φ)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a) ∧
      ∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a)))
    (hF0 : f (fun _ => false) ≠ 0) :
    ∀ p q r : Fin n, p ≠ q → p ≠ r → q ≠ r →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) q true) ≠ 0 →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) r true) ≠ 0 → False := by sorry

end FullHolant.Supplement
