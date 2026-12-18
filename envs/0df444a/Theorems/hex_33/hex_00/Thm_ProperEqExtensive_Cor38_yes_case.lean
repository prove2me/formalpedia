-- Prove2me | Theorems.hex_33.hex_00.Thm_ProperEqExtensive_Cor38_yes_case
-- name    : ProperEqExtensive.Cor38.yes_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:36:06.716488+00:00
-- url     : https://prove2.me/theorems/3300e863-ae94-5ecd-9b50-198d5baeea2b
-- title:
--   Corollary 3.8 (yes case): an optimizer of $\langle w,z\rangle$ paired with $y=1$ is a proper equilibrium
-- statement:
--   Let $w \in \mathbb Z^d$ be a Partition instance and consider the two-player identical-interest polytope game of the proof of Theorem 3.3: player 1 plays in
--
--   $$
--   X = \{(t,z) \in [0,1]\times\mathbb R^d : \|z\|_\infty \le 1-t,\ \langle w,z\rangle \le 1-t\},
--   $$
--
--   with pure strategies the vertices of $X$, player 2 has pure strategies $0$ and $1$, and both receive
--
--   $$
--   u((t,z),y) = -\tfrac12 t + \langle w,z\rangle + \frac{y}{3(1+\|w\|_1)}\,(1-\langle w,z\rangle-2t).
--   $$
--
--   Let $x^* = (0, z^*)$ with $z^*_i = \operatorname{sign}(w_i)/\|w\|_1$ (so $x^* = 0$ when $w = 0$); $x^*$ maximizes $\langle w,z\rangle$ over $X$. If $w$ has a partition ($z \in \{-1,1\}^d$ with $\langle w,z\rangle = 0$), then the profile $(x^*, 1)$ is a normal-form proper equilibrium.
--
--   This is the yes-direction of Corollary 3.8: since player 1's ordering of its pure strategies does not depend on player 2, any maximizer of $\langle w, z\rangle$ can be completed to a proper equilibrium by player 2's forced action.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Corollary 3.8 and the paragraph before it, p. 9 (PDF p. 11); game of the proof of Theorem 3.3, p. 8

import Mathlib
import Definitions.hex_2d.hex_b2.Def_ProperEqExtensive_PartRed

namespace ProperEqExtensive.Cor38

open ProperEqExtensive

theorem yes_case {d : ℕ} (w : Fin d → ℤ) (hw : HasPartition w) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w)) :
    (partGame w V0).IsProperEqPoint
      (Fin.cases (motive := fun i => Fin (partDims d i) → ℝ)
        (ratVec (Fin.cons (0 : ℚ) (fun i : Fin d => ((w i).sign : ℚ) / wnorm1Q w) : Fin (d + 1) → ℚ))
        (fun _ _ => 1)) := by sorry

end ProperEqExtensive.Cor38
