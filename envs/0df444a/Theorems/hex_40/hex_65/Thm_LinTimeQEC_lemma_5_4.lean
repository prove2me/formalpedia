-- Prove2me | Theorems.hex_40.hex_65.Thm_LinTimeQEC_lemma_5_4
-- name    : LinTimeQEC.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:43.944255+00:00
-- url     : https://prove2.me/theorems/40656bcf-5420-57b3-9d25-ae449d49d5d1
-- title:
--   Lemma 5.4 (p. 31): parallel Z-error reduction by Algorithm 4 (corrected: nonzero error)
-- statement:
--   Let $\Delta_1,\Delta_2>0$, $\eta_1,\eta_2>0$, $\varepsilon_1,\varepsilon_2\le1/8$ with $\varepsilon_1<2/\Delta_1$, $\varepsilon_2<2/\Delta_2$, and $\rho$ with $128\Delta_1'^2/\Delta_2\le1$ for $\Delta_1'=\rho\Delta_1$ (128). There are $\alpha,\beta,\gamma>0$ such that for all $n,m$ with $n=\rho m$, every $(n,m,\Delta_1,\Delta_2,\eta_1,\eta_2,\varepsilon_1,\varepsilon_2)$ lossless Z-graph and every nonzero Z error with $|Z_q|\le\alpha n$ (129), $|Z_z|\le\beta m$ (130), $|Z_x|\le\gamma m$ (131), Algorithm 4 on $\sigma_x=Z_x+AZ_q+CZ_z$ gives $|Z_{Res}+\tilde Z_{Res}|<\frac{128}{\Delta_1}\max(|Z_q|,|Z_x|+|Z_z|)$ (132).
--
--   Differences from the source:
--   - correction: all Z errors with |Zq| ≤ αn, |Zz| ≤ βm, |Zx| ≤ γm → the error (Zq, Zz, Zx) is nonzero; reason: at the zero error both sides of (132) are 0 and the strict "<" fails; the excluded case is the zero error only; the strict bound is kept. See DISPROOF.md
--   - reading: "there exist small enough constants α, β, γ" → ∃ α β γ > 0 chosen before n, m and the graph, depending only on ρ = n/m, Δ1, Δ2, η1, η2 and the ε’s; reason: this is how Lemmas 4.1-4.2 and Section 7 use them; the proof’s constraints (81), (83), (85), (111) involve only these quantities
--   - reading: an (n, m, Δ1, Δ2, η1, η2, ε1, ε2) lossless Z-graph (degrees are integers, η’s are the expansion radii) → 0 < Δ1, 0 < Δ2, 0 < η1, 0 < η2; reason: lossless Z-graphs are only ever produced with positive degrees and η1, η2 > 0 (Theorems 3, 4); the bounds divide by Δi (undefined at 0) and the proof takes 0 < α ≤ η1, 0 < β ≤ η2
--   - encoding: Δ′1 = (n/m)Δ1 in (128) → Δ′1 = ρΔ1 with n = ρm; reason: same value whenever m > 0
-- source:
--   arXiv:2603.04543v2, Lemma 5.4, p. 31

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

namespace LinTimeQEC

/-- **Lemma 5.4** (arXiv:2603.04543v2, p. 31; corrected: nonzero error). Consider the quantum
error-reduction code built from an `(n, m, Δ1, Δ2, η1, η2, ε1, ε2)` lossless Z-graph with
`ε1, ε2 ≤ 1/8`, `ε1 < 2/Δ1`, `ε2 < 2/Δ2` and `128 Δ1′²/Δ2 ≤ 1` (128), `Δ1′ = (n/m)Δ1`. There
are constants `α, β, γ > 0` (depending only on `ρ = n/m`, the degrees, the `η`'s and the `ε`'s)
such that for every nonzero Z error with `|Zq| ≤ αn` (129), `|Zz| ≤ βm` (130), `|Zx| ≤ γm`
(131), at the end of the parallel error-reduction algorithm for Z errors (Algorithm 4)
`|ZRes + Z̃Res| < (128/Δ1) max(|Zq|, |Zx| + |Zz|)` (132). -/
theorem lemma_5_4 (Δ1 Δ2 : ℕ) (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (η1 η2 ε1 ε2 ρ : ℝ)
    (hη1 : 0 < η1) (hη2 : 0 < η2) (hε1 : ε1 ≤ 1 / 8) (hε2 : ε2 ≤ 1 / 8)
    (hε1' : ε1 < 2 / Δ1) (hε2' : ε2 < 2 / Δ2) (h128 : 128 * (ρ * Δ1) ^ 2 / Δ2 ≤ 1) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2,
      ∀ (Zq : Fin n → ZMod 2) (Zx Zz : Fin m → ZMod 2),
        ¬ (Zq = 0 ∧ Zz = 0 ∧ Zx = 0) →
        (wt Zq : ℝ) ≤ α * n → (wt Zz : ℝ) ≤ β * m → (wt Zx : ℝ) ≤ γ * m →
        (wt (G.toZGraph.zRes Zq Zz + G.toZGraph.alg4 (G.toZGraph.sigmaX Zx Zq Zz)) : ℝ) <
          128 / Δ1 * max (wt Zq : ℝ) (wt Zx + wt Zz) := by sorry

end LinTimeQEC
