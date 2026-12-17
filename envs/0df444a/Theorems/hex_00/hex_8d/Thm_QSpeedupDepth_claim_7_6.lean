-- Prove2me | Theorems.hex_00.hex_8d.Thm_QSpeedupDepth_claim_7_6
-- name    : QSpeedupDepth.claim_7_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:22.021166+00:00
-- url     : https://prove2.me/theorems/008d57e5-f07d-548b-bc4b-996b64ddb521
-- title:
--   Claim 7.6 (p. 27): D^(quad,r) separates x from y with probability ≥ (1/3)min{1, (Σ√Pr_{D^(r')}[x_S ≠ y_S])²}
-- statement:
--   For every $t$-parallel $d$-round algorithm, $x\in\{0,1\}^N$, $r\in[d]$ and $y$, with $D_x^{(\mathrm{quad},r)}$ the product distribution (19) (the law of the union of $(r-r'+1)^2$ independent samples from each $D_x^{(r')}$):
--   $$\Pr_{S\sim D_x^{(\mathrm{quad},r)}}[x_S\ne y_S]\ge\tfrac13\min\Big\{1,\Big(\sum_{r'\in[r]}\sqrt{\Pr_{S\sim D_x^{(r')}}[x_S\ne y_S]}\Big)^2\Big\}.$$
--
--   Differences from the source:
--   - encoding: the product distribution (19) → Dquad (law of the union of the independent samples); reason: S ∼ (19) is the union of the sampled sets
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Claim 7.6, p. 27

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Claim 7.6** (arXiv:2608.19158v1, p. 27). With `D_x^{(quad,r)}` the product distribution (19),
for all `x, y`: `Pr_{S∼D_x^{(quad,r)}}[x_S ≠ y_S] ≥ (1/3) min{1, (Σ_{r'∈[r]} √Pr_{S∼D_x^{(r')}}[x_S ≠ y_S])²}`. -/
theorem claim_7_6 : ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ), 1 ≤ r → r ≤ d →
    ∀ y : Cube N,
      1 / 3 * min 1 ((∑ r' ∈ Finset.Icc 1 r,
          Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2) ≤
        prS (A.Dquad r x) (fun S => ∃ i ∈ S, x i ≠ y i) := by sorry

end QSpeedupDepth
