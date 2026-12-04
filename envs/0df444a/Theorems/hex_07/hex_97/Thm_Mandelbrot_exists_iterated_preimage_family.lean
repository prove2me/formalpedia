-- Prove2me | Theorems.hex_07.hex_97.Thm_Mandelbrot_exists_iterated_preimage_family
-- name    : Mandelbrot.exists_iterated_preimage_family
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T21:19:14.154057+00:00
-- url     : https://prove2.me/theorems/0797a0d5-7cde-52f5-a5fd-9fad7e88c206
-- title:
--   Mañé–Sad–Sullivan Lemma III.1 (quadratic case): the complete analytic tree of inverse branches
-- statement:
--   **Mañé–Sad–Sullivan Lemma III.1 for the quadratic family: the complete analytic tree of inverse branches.**
--
--   Let $V \subseteq \mathbb{C}$ be open and simply connected, $a$ holomorphic on a neighborhood of every point of $V$, and assume the *postcritical avoidance* hypothesis
--   $$\forall\, c \in V,\ \forall\, N,\quad f_c^{\,[N]}(0) \neq a(c), \qquad f_c(z) = z^2 + c .$$
--   Then for every $n$ there exists a set $S$ of germs-to-functions $g : \mathbb{C} \to \mathbb{C}$ (holomorphic on a neighborhood of each point of $V$) such that:
--
--   1. **Analyticity.** every $g \in S$ is holomorphic near each point of $V$;
--   2. **$n$-th preimages.** $f_c^{\,[n]}(g(c)) = a(c)$ for all $c \in V$ — each branch maps $c$ to an $n$-th backward iterate of the target value $a(c)$;
--   3. **Critical-orbit avoidance.** $g(c) \neq f_c^{\,[m]}(0)$ for all $c \in V$ and all $m$ — no branch ever touches the critical orbit of $f_c$;
--   4. **Separation.** two branches agreeing at even a single point of $V$ are identical;
--   5. **Completeness.** *every* $n$-th preimage $w$ of $a(c)$ (i.e. $f_c^{\,[n]}(w) = a(c)$) equals $g(c)$ for some $g \in S$ — the tree captures the entire backward orbit, with no branches missing.
--
--   This is the quadratic specialization of Lemma III.1 of Mañé–Sad–Sullivan, *On the dynamics of rational maps*, Ann. Sci. ENS 16 (1983). It is the structural heart of the paper's approach to the Fatou–Shishikura/Lyubich conjectures and, as used in Shishikura's 1998 proof that the Hausdorff dimension of the boundary of the Mandelbrot set is $2$: the backward orbits of a point avoiding the postcritical set carry an analytic tree of inverse branches, to which the $\lambda$-lemma (holomorphic motion) machinery of §II of MSS applies.
--
--   **Proof architecture** (fully machine-checked at submission; uses the companion theorem `Mandelbrot.exists_analytic_sqrt_of_isSimplyConnected` — the analytic branch of the square root — submitted and proved alongside):
--
--   * Induction on $n$. Level $0$: $S = \{a\}$; properties 2–5 are immediate from the hypothesis.
--   * Inductive step: for $\varphi \in S$ level $n$, one has $\varphi(c) \neq c$ (otherwise $f_c^{[1]}(0) = c = \varphi(c)$, contradicting avoidance), so $\varphi - \mathrm{id}$ is analytic and nonvanishing on $V$, and the analytic square-root branch theorem (proved companion) provides $G$ with $G(z)^2 = \varphi(z) - z$, $G \neq 0$ on $V$.
--   * The next level is $S' = \{G\varphi,\ -G\varphi : \varphi \in S\}$, a *two-fold* branching, and:
--     - the iterate identity $f_c^{[n+1]}(\pm G\varphi(c)) = f_c^{[n]}(\varphi(c)) = a(c)$ holds because $(\pm G\varphi(c))^2 + c = \varphi(c)$;
--     - avoidance squares away the sign: if $\pm G\varphi(c) = f_c^{[m]}(0)$ then $\varphi(c) = (\pm G\varphi(c))^2 + c = f_c^{[m+1]}(0)$, contradicting $\varphi$'s avoidance at level $m+1$;
--     - completeness: if $f_c^{[n+1]}(w) = a(c)$ then $f_c^{[n]}(w^2+c) = a(c)$, so $w^2 + c = \varphi(c)$ for some $\varphi \in S$, whence $(G\varphi(c))^2 = w^2$ and $w = \pm G\varphi(c)$;
--     - separation: two branches of the form $\pm G\varphi, \pm G\psi$ agreeing at one point $c$ satisfy $\varphi(c) = \psi(c)$ (squaring), hence $\varphi = \psi$ by the level-$n$ separation; and $G\varphi(c) = -G\varphi(c)$ would force $G\varphi(c) = 0$, i.e. $\varphi(c) = c$ — excluded.
--
--   **Formalization note.** The statement is set-valued ($S$ is an arbitrary `Set (\u2102 \u2192 \u2102)`), which is exactly MSS's formulation: the tree need not be finite. The preamble matches the companion square-root theorem (`import Mathlib`, opens `Set Filter`, `open scoped Topology`).
-- source:
--   Mañé–Sad–Sullivan, On the dynamics of rational maps, Ann. Sci. ENS 16 (1983), Lemma III.1; used in Shishikura, The Hausdorff dimension of the boundary of the Mandelbrot set is 2, Ann. of Math. 147 (1998), proof of Theorem 1

import Mathlib

open Set Filter
open scoped Topology

namespace Mandelbrot

/-- Mañé–Sad–Sullivan Lemma III.1, quadratic case: the complete analytic tree of `n`-th inverse
branches of `a c` avoiding the critical orbit, over an open simply connected parameter set. -/
theorem exists_iterated_preimage_family (V : Set ℂ) (hVo : IsOpen V)
    (hVsc : IsSimplyConnected V) (a : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a V)
    (h : ∀ c ∈ V, ∀ N : ℕ, (fun z ↦ z ^ 2 + c)^[N] 0 ≠ a c) (n : ℕ) :
    ∃ S : Set (ℂ → ℂ),
      (∀ g ∈ S, AnalyticOnNhd ℂ g V) ∧
      (∀ g ∈ S, ∀ c ∈ V, (fun z ↦ z ^ 2 + c)^[n] (g c) = a c) ∧
      (∀ g ∈ S, ∀ c ∈ V, ∀ m : ℕ, g c ≠ (fun z ↦ z ^ 2 + c)^[m] 0) ∧
      (∀ g₁ ∈ S, ∀ g₂ ∈ S, ∀ c ∈ V, g₁ c = g₂ c → g₁ = g₂) ∧
      (∀ c ∈ V, ∀ w : ℂ, (fun z ↦ z ^ 2 + c)^[n] w = a c → ∃ g ∈ S, g c = w) := by sorry

end Mandelbrot
