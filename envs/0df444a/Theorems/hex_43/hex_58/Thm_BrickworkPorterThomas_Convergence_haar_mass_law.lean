-- Prove2me | Theorems.hex_43.hex_58.Thm_BrickworkPorterThomas_Convergence_haar_mass_law
-- name    : BrickworkPorterThomas.Convergence.haar_mass_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:11.723133+00:00
-- url     : https://prove2.me/theorems/4358dd42-e426-55f1-b955-25deddc08d01
-- title:
--   The mass of a Haar random state on r coordinates is Beta(r, D-r)
-- statement:
--   Let $D=2^N$, $u\in\mathbb C^D$ a unit vector, $V$ Haar on $\mathrm{SU}(D)$ and $T$ a set of $r$ computational basis strings with $0<r<D$. Then both
--
--   $$
--   \sum_{y\in T}|(Vu)_y|^2\qquad\text{and}\qquad\sum_{y\in T}|(u^{\mathsf T}V)_y|^2
--   $$
--
--   are distributed as $\mathrm{Beta}(r,D-r)$. In particular $|\langle b|U|0^n\rangle|^2\sim\mathrm{Beta}(1,d-1)$ for Haar $U$ (the exact Porter–Thomas law of Definition 2.2), the output of a single Haar $\mathrm{SU}(4)$ gate is $\mathrm{Beta}(1,3)$ (Lemma 5.2), and two of its four outcome probabilities sum to a $\mathrm{Beta}(2,2)$ variable (Lemma A.2).
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Definition 2.2 (p. 5), Eq. (104) (p. 15), Lemma A.2 (pp. 23–24)

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem haar_mass_law (N : ℕ) (u : Bits N → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1)
    (T : Finset (Bits N)) (hT : 0 < T.card) (hT2 : T.card < 2 ^ N) :
    (haarSU (Bits N)).map (fun V => ∑ y ∈ T, ‖(Matrix.mulVec V.val u) y‖ ^ 2) =
        ProbabilityTheory.betaMeasure T.card ((2 ^ N - T.card : ℕ) : ℝ) ∧
    (haarSU (Bits N)).map (fun V => ∑ y ∈ T, ‖(Matrix.vecMul u V.val) y‖ ^ 2) =
        ProbabilityTheory.betaMeasure T.card ((2 ^ N - T.card : ℕ) : ℝ) := by sorry

end BrickworkPorterThomas.Convergence
