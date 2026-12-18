-- Prove2me | Theorems.hex_1f.hex_d9.Thm_PluralismPairwise_Main_theorem_4_3
-- name    : PluralismPairwise.Main.theorem_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:07.322592+00:00
-- url     : https://prove2.me/theorems/1fd9dd9d-4119-5dab-b20c-c1c86aab1494
-- title:
--   Theorem 4.3 — capture of linear S-RUMs
-- statement:
--   On every nonempty finite task, let $\psi$ take values in $[0,1]^d$, let $\theta\ge0$ with $\|\theta\|_1>0$, set $V_\theta(x,y)=\langle\theta,\psi(x,y)\rangle$ and $\omega=\theta/\|\theta\|_1$. For every $\beta>0$, the S-RUM response at $\beta$ equals on all four responses the zero-threshold response of the linear priority model at $\beta'=\beta|X|\|\theta\|_1$. Over every rule subset, their aggregate-optimal rule sets are equal.
--
--   Differences from the source:
--   - reading: the source leaves the class $\Omega$ in Definition 4.1 undefined → Lean uses the simplex vector $\theta/\|\theta\|_1$ constructed in the theorem; reason: nonnegativity and positive $\ell_1$ norm prove it is exactly a simplex weight
--   - encoding: the source writes equivalence of response models → Lean states equality of all four response coordinates at every query with the exact displayed $\beta'$; reason: this expands, but does not change, the source equality
--   - encoding: Definition 4.1 and $\beta'=\beta|X|\|\theta\|_1$ use a positive $|X|$ → Lean binds a nonempty input type; reason: this excludes only the undefined empty-task average and the degenerate $\beta'=0$
-- source:
--   arXiv:2607.02672v2, Theorem 4.3, p. 23 (PDF 24)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Theorem 4.3, p. 23 (PDF 24). -/
theorem theorem_4_3 {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {Y : X → Type*} [∀ x, Fintype (Y x)] {d : ℕ} (psi : (x : X) → Y x → Fin d → ℝ)
    (hpsi : FeatureBounded psi) (theta : Fin d → ℝ) (htheta : ∀ j, 0 ≤ theta j)
    (htheta_pos : 0 < l1 theta) (h : LinkFunction)
    (phi : RuleAggregator (Rule X Y)) (hunanimous : Unanimous phi) :
    let w : Fin d → ℝ := fun j => theta j / l1 theta
    ∀ beta, 0 < beta →
      (∀ q, srumResponse h beta (linearScore theta psi) q =
        zeroResponse h (beta * (Fintype.card X : ℝ) * l1 theta)
          phi (linearPriorityModel psi w) q) ∧
      (∀ S : Set (Rule X Y),
        argMaxOn S (aggregateUtility (linearPriorityModel psi w)) =
          argMaxOn S (fun F => ∑ x, linearScore theta psi x (F x))) := by sorry

end PluralismPairwise.Main
