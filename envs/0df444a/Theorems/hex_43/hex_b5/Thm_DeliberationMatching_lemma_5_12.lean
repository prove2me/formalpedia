-- Prove2me | Theorems.hex_43.hex_b5.Thm_DeliberationMatching_lemma_5_12
-- name    : DeliberationMatching.lemma_5_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:19.797148+00:00
-- url     : https://prove2.me/theorems/43b515d4-c8de-519f-bdce-c72c51991fdd
-- title:
--   Lemma 5.12 — averaging two voters' $(X,Y)$ does not increase the objective of Eq. (9)
-- statement:
--   In the mass model, let $R>0$ and let $u\ne v$ be two voter points of equal mass. Replacing $(X(u),Y(u))$ and $(X(v),Y(v))$ both by $(\mu,\nu)=\big(\tfrac{X(u)+X(v)}2,\tfrac{Y(u)+Y(v)}2\big)$ does not increase $\Phi_R(X,Y)=\mathbb EX+(R+1)\mathbb EY+R\,\mathbb E[Z_{\min}]$, where $Z_{\min}$ is recomputed with the new sup-norms.
--
--   Differences from the source:
--   - reading: two voters u, v of the electorate → two distinct points of equal mass ρ(u) = ρ(v) in the mass model; reason: voters of a finite electorate carry equal mass; the lemma is applied to the Section 5.2 relaxation
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Lemma 5.12, p. 21 (PDF 23)

import Mathlib
import Definitions.hex_fe.hex_18.Def_DeliberationMatching_MassModel

set_option autoImplicit false

namespace DeliberationMatching

/-- **Lemma 5.12** (arXiv:2511.00986v2, p. 21), in the mass model: for two voters `u ≠ v` of equal
mass, replacing both `(X(u), Y(u))` and `(X(v), Y(v))` by their average `(μ, ν)` does not increase
the objective of Eq. (9), `Φ_R(X, Y) = E X + (R + 1) E Y + R E[Z_min]`, where `Z_min` is
recomputed with the new sup-norms. -/
theorem lemma_5_12 {V : Type} [Fintype V] [DecidableEq V] (ρ : V → ℝ) (hρ : IsMassDistribution ρ)
    (X Y : V → ℝ) (R : ℝ) (hR : 0 < R) (u v : V) (huv : u ≠ v) (hρuv : ρ u = ρ v) :
    Phi R ρ (Function.update (Function.update X u ((X u + X v) / 2)) v ((X u + X v) / 2))
        (Function.update (Function.update Y u ((Y u + Y v) / 2)) v ((Y u + Y v) / 2)) ≤
      Phi R ρ X Y := by sorry

end DeliberationMatching
