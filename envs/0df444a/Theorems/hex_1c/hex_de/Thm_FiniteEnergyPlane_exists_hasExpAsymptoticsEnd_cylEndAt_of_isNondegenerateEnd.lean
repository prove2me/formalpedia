-- Prove2me | Theorems.hex_1c.hex_de.Thm_FiniteEnergyPlane_exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd
-- name    : FiniteEnergyPlane.exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T22:53:52.04922+00:00
-- url     : https://prove2.me/theorems/1cdec8cd-1b53-5741-8b78-14172f8d6257
-- title:
--   Exponential C-infinity convergence at a nondegenerate interior puncture of a finite-energy curve
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level with Reeb flow and contact planes $\xi$, let $J$ be a $d\lambda_0$-compatible complex structure on $\xi$, and let $\tilde J$ be the induced almost complex structure on the symplectization $\mathbb{R}^{2n+2}\setminus\{0\}\cong\mathbb{R}\times S$, in which a point is written $(a,w)$.
--
--   Let $z\in\mathbb{C}$, $r>0$, and let $u$ be a finite-energy $\tilde J$-holomorphic curve on the punctured disc $B_r(z)\setminus\{z\}$. Use the cylindrical coordinates $(s,t)\mapsto z+e^{-2\pi s}e^{-2\pi i t}$ at $z$ and write $u=(a,w)$ in them. Let $P=(x,T)$ be a periodic Reeb orbit (not assumed nondegenerate) and $\varepsilon\in\{1,-1\}$. Assume the end of $u$ at $z$ is nondegenerate over $P$ with sign $\varepsilon$ in the sense of Hryniewicz, Definition 2.9: there are $d,c\in\mathbb{R}$ and $\beta>0$ such that, uniformly in $t$ as $s\to+\infty$,
--   $$a(s,t)-\varepsilon Ts-d\to0,\qquad e^{\beta s}\bigl(w(s,t)-x(\varepsilon Tt+c)\bigr)\to0.$$
--
--   Then there is a rate $b>0$ and constants $d',c'$ such that $a(s,t)-\varepsilon Ts-d'$ and $w(s,t)-x(\varepsilon Tt+c')$ decay like $e^{-bs}$ together with all their derivatives: $u$ converges to the trivial cylinder over $P$ exponentially fast in $C^\infty$ at $z$.
--
--   Role: exponential $C^\infty$ asymptotics at a puncture placed anywhere in the domain, in the coordinates used for punctured disks; used to build graph charts around the punctured disks of Theorem 1.15 of Hofer–Wysocki–Zehnder, *Properties III* (1999).
--
--   **Formalization Note** The symplectization coordinates are `aCoord H` and `proj H`; along the end they are `endA H u (cylEndAt z)` and `endW H u (cylEndAt z)`, where `cylEndAt z s t = cwLoop z (exp (-2πs)) t`. The hypotheses are `IsStrictlyStarShapedLevel H`, `IsCompatibleXiStructure H J`, `IsFiniteEnergyCurve H J (ball z r \ {z}) u` and `IsNondegenerateEnd H u (cylEndAt z) Q ε` with `ε = 1 ∨ ε = -1`; the conclusion is `∃ b > 0, HasExpAsymptoticsEnd H u (cylEndAt z) Q ε b`, where `HasExpAsymptoticsEnd` asks both differences to satisfy `ExpDecayCInfty` with rate `b`.
-- source:
--   C. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. Amer. Math. Soc. 364 (2012), Definition 2.9 and Theorem 2.11; H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations I: asymptotics, Ann. IHP Anal. Non Lin. 13 (1996), Theorem 1.3

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Exponential `C^∞` asymptotics at an interior puncture. Let `u` be a finite-energy
`J̃`-holomorphic curve on the punctured disc `B(z, r) \ {z}` whose end at `z` (in the cylindrical
coordinates `cylEndAt z`) is nondegenerate over a periodic Reeb orbit `Q` with sign `ε = ±1`
(`IsNondegenerateEnd`; `Q` itself is not assumed nondegenerate). Then for some rate `b > 0` the end
converges to the trivial cylinder over `Q` exponentially fast in `C^∞`
(`HasExpAsymptoticsEnd H u (cylEndAt z) Q ε b`). -/
theorem exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : IsFiniteEnergyCurve H J (ball z r \ {z}) u) (Q : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ b > 0, HasExpAsymptoticsEnd H u (cylEndAt z) Q ε b := by
  sorry

end FiniteEnergyPlane
