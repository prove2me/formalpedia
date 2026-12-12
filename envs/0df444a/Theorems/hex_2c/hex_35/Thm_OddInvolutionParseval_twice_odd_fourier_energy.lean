-- Prove2me | Theorems.hex_2c.hex_35.Thm_OddInvolutionParseval_twice_odd_fourier_energy
-- name    : OddInvolutionParseval.twice_odd_fourier_energy
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T16:24:45.855561+00:00
-- url     : https://prove2.me/theorems/2c35c316-5afb-570d-ab37-4116388da5fa
-- title:
--   Exact Fourier energy on characters odd under an involution
-- statement:
--   Let $G$ be a finite abelian group, written additively, and let $t\in G$ satisfy $t+t=0$. For every real-valued function $f$ on $G$, set $\widehat f(\chi)=\sum_{x\in G} f(x)\chi(x)$ over the complex characters of $G$. Then
--   $$
--   2\sum_{\chi(t)=-1}|\widehat f(\chi)|^2
--   =|G|\left(\sum_{x\in G}f(x)^2-\sum_{x\in G}f(x)f(t+x)\right).
--   $$
-- source:
--   The finite-group identity in the odd-spectrum note (Lean handoff R21, §1). The orthogonality input is Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality, AddChar.sum_apply_eq_ite.

import Mathlib
open scoped BigOperators Classical

theorem OddInvolutionParseval.twice_odd_fourier_energy {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (t : G) (ht : t + t = 0) :
    2 * (∑ ψ : AddChar G ℂ with ψ t = -1, ‖∑ x : G, (f x : ℂ) * ψ x‖ ^ 2) =
      (Fintype.card G : ℝ) *
        ((∑ x : G, f x ^ 2) - ∑ x : G, f x * f (t + x)) := by sorry
