-- Prove2me | Theorems.hex_3e.hex_10.Thm_ProperEqExtensive_Cor38_optimizer_proper
-- name    : ProperEqExtensive.Cor38.optimizer_proper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:04:37.55262+00:00
-- url     : https://prove2.me/theorems/3e10f8d3-5999-559e-91e0-0b8b033e562d
-- title:
--   Optimizers of $\langle w,z\rangle$ extend to proper equilibria of the Partition game
-- statement:
--   In the Partition game of Theorem 3.3, every optimizer of $\langle w,z\rangle$ is player 1's part of a proper equilibrium, and player 2's part is determined by the Partition instance.
--
--   Let $w\in\mathbb Z^d$, $w\neq0$, be a Partition instance, and consider the two-player identical-interest polytope game of Theorem 3.3. Player 1 chooses a vertex of
--   $$X=\{(t,z)\in[0,1]\times\mathbb R^d:\ \|z\|_\infty\le 1-t,\ \langle w,z\rangle\le 1-t\},$$
--   player 2 chooses $y\in\{0,1\}$, and both receive
--   $$u((t,z),y)=-\tfrac12 t+\langle w,z\rangle+\frac{y}{3(1+\|w\|_1)}\bigl(1-\langle w,z\rangle-2t\bigr).$$
--   Let $x^*=(t^*,z^*)\in X$ maximize $\langle w,z\rangle$ over $X$. Then:
--
--   1. if the instance has a solution ($\langle w,\zeta\rangle=0$ for some $\zeta\in\{-1,1\}^d$), the profile $(x^*,1)$ is a normal-form proper equilibrium;
--   2. if the instance has no solution, the profile $(x^*,0)$ is a normal-form proper equilibrium.
--
--   In particular, one of the two profiles $(x^*,0)$, $(x^*,1)$ is a proper equilibrium, which is the claim stated just before Corollary 3.8 of the source: "In the above proof, P1's order of pure strategies does not depend at all on P2's strategy. Thus, if $x^*=(t,z)$ is any optimizer of $\langle w,z\rangle$, then one of the two profiles $(x^*,0)$ and $(x^*,1)$ is a proper equilibrium." Together with Theorem 3.3, which forces $y=1$ (respectively $y=0$) in every proper equilibrium of a yes (respectively no) instance, this is what makes checking properness NP-hard.
--
--   The hypothesis $w\neq0$ is needed: for $w=0$ every point of $X$, including $\bot=(1,0)$, maximizes $\langle w,z\rangle$, but $\bot$ is player 1's strictly worst pure strategy and is never played in a proper equilibrium.
--
--   **Formalization Note** The game is `partGame w V0` from the platform definition `ProperEqExtensive_PartRed`, where `V0` is the vertex set of $X$ = `partX w`, $\langle w,z\rangle$ is `wz w`, and a profile of points is a proper equilibrium point if it is the expectation of a normal-form proper equilibrium (`IsProperEqPoint`).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 3, p. 9 (PDF p. 11): paragraph after Remark 3.7, preceding Corollary 3.8; game of Theorem 3.3 (p. 8).

import Mathlib
import Definitions.hex_2d.hex_b2.Def_ProperEqExtensive_PartRed

namespace ProperEqExtensive.Cor38

open ProperEqExtensive

theorem optimizer_proper {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (xs : Fin (d + 1) → ℝ) (hxs : xs ∈ partX w) (hopt : ∀ v ∈ partX w, wz w v ≤ wz w xs) :
    (HasPartition w → (partGame w V0).IsProperEqPoint
        (Fin.cases (motive := fun i => Fin (partDims d i) → ℝ) xs (fun _ _ => 1))) ∧
      (¬ HasPartition w → (partGame w V0).IsProperEqPoint
        (Fin.cases (motive := fun i => Fin (partDims d i) → ℝ) xs (fun _ _ => 0))) := by sorry

end ProperEqExtensive.Cor38
