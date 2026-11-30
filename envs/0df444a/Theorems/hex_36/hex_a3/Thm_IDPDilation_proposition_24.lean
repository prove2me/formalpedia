-- Prove2me | Theorems.hex_36.hex_a3.Thm_IDPDilation_proposition_24
-- name    : IDPDilation.proposition_24
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:19:51.85016+00:00
-- url     : https://prove2.me/theorems/36a3fa6d-f895-5701-8913-760715d10651
-- title:
--   Lower bound $M\ge\operatorname{lcm}\{1,\dots,\Delta^{2^{d-5}}-1\}=2^{\Delta^{\Omega(2^d)}}$ on the period for bounded dual treedepth (Ligthart, Proposition 24)
-- statement:
--   Let $d\ge5$ and $\Delta\ge1$, and put $m'=2^{d-5}$ and $\Gamma=\Delta^{m'}-1$. There exist a constraint matrix $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$ of dual treedepth at most $d$ and an integer objective vector $c\in\mathbb Z^n$ such that the following holds for the value function
--
--   $$h(b)=\min\{c^\top x\mid Ax=b,\ x\in\mathbb Z^n_{\ge0}\}.$$
--
--   If $M\ge1$ is such that $z\mapsto h(Mz)$ is convex extensible along every line, i.e. its restriction to the lattice points of every line in $\mathbb R^m$ has a convex extension, then
--
--   $$M\ \ge\ \operatorname{lcm}\{1,2,\dots,\Gamma\}=2^{\Omega(\Gamma)}=2^{\Delta^{\Omega(2^d)}} .$$
--
--   This shows that the doubly exponential dependence on the treedepth of the dilation factor in Corollary 13 (used in Proposition 11 of the mission source) cannot be avoided in general.
--
--   **Formalization Note** The objective is encoded as the separable function $f$ with $f_j(x)=c_jx$ for $x\ge0$ and $+\infty$ otherwise, and the value function is the platform's `valueFn A f 0 M`. Convex extensibility along lines uses `ConvexExtensibleOnExt` on $\{z:z\in L\}$ for every affine line $L$, as in the platform's Proposition 23 (`IDPDilation.period_lower_bound`). Dual treedepth is `IDPDilation.DualTDLe`. The source states the bound asymptotically; here it is the explicit $\operatorname{lcm}\{1,\dots,\Delta^{2^{d-5}}-1\}$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 31–32, Proposition 24 and its proof (m′ = 2^{d−5}, Γ = Δ^{m′} − 1, encoding of the construction of Proposition 23 with the matrices A_N of eq. (22)); cited as [Lig26] in the mission source, where Corollary 13 gives the matching upper bound used for Proposition 11.

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

open FourBlockIP.FPT

theorem proposition_24 (d Δ : ℕ) (hd : 5 ≤ d) (hΔ : 1 ≤ Δ) :
    ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (cost : Fin n → ℤ) (f : SepConvexExt n),
      (∀ i j, |A i j| ≤ (Δ : ℤ)) ∧ DualTDLe A d Finset.univ ∧
      (∀ (j : Fin n) (x : ℝ), f.coord j x = if 0 ≤ x then (((cost j : ℝ) * x : ℝ) : EReal) else ⊤) ∧
      ∀ M : ℕ, 1 ≤ M →
        (∀ Lline : AffineSubspace ℝ (Fin m → ℝ), Module.finrank ℝ Lline.direction = 1 →
          ConvexExtensibleOnExt (valueFn A f 0 M) {z | castVec z ∈ Lline}) →
        (Finset.Icc 1 (Δ ^ (2 ^ (d - 5)) - 1)).lcm id ≤ M := by sorry

end IDPDilation
