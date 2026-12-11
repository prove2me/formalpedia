-- Prove2me | Theorems.hex_46.hex_cf.Thm_SpecBeyondKW_proposition_4_1
-- name    : SpecBeyondKW.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:25.283836+00:00
-- url     : https://prove2.me/theorems/46cf36ff-ae11-5f84-9451-ce9ba3ab9408
-- title:
--   Proposition 4.1 — the A_GPS plug-in estimator tr(Oσ̂) is sub-gamma
-- statement:
--   Let $|u\rangle\in\mathbb C^D$ be a pure state and $\hat\sigma$ the output of $\mathcal A_{GPS}$ on $n$ copies of $|u\rangle$. If $O$ is PSD with $\|O\|_\infty\le1$, then $X=\mathrm{tr}(O\hat\sigma)$ is $(v,c)$-sub-gamma with $v=\frac{2\mathrm{tr}(O^2)+4n\,\mathrm{tr}(O^2|u\rangle\langle u|)}{n^2}$, $c=\frac1n$. More generally, if $O$ is any observable with $\|O\|_\infty\le1$, then $X$ is $(2v,2c)$-sub-gamma.
--
--   Differences from the source:
--   - encoding: X = tr(Oσ̂) (real for Hermitian O) → the real part of tr(Oσ̂) under hayashiLaw n u; reason: σ̂ and O are Hermitian, so the trace is real
--   - encoding: n copies, D-dimensional → 0 < n, 0 < D; reason: excludes the undefined cases (division by n, no unit vector in ℂ⁰)
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Proposition 4.1, p. 22 (PDF 22)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Proposition 4.1** (the `A_GPS`-based plug-in estimator is sub-gamma), arXiv:2607.27117v1, p. 22. Let
`|u⟩ ∈ ℂ^D` be a pure state and `σ̂` the output of `A_GPS` on `n` copies of `|u⟩` (Hayashi's
outcome `|v⟩ ∼ hayashiLaw n u`, `σ̂ = gpsEst n v`). If `O` is positive semidefinite with
`‖O‖_∞ ≤ 1`, then `X = tr(O σ̂)` is `(v, c)`-sub-gamma with
`v = (2 tr(O²) + 4n tr(O² |u⟩⟨u|))/n²`, `c = 1/n`. More generally, if `O` is any observable
(Hermitian) with `‖O‖_∞ ≤ 1`, then `X` is `(2v, 2c)`-sub-gamma. -/
theorem proposition_4_1 (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ) (hu : IsUnitVec u)
    (O : Matrix (Fin D) (Fin D) ℂ) (hOn : opNorm O ≤ 1) :
    let vpar : ℝ := (2 * rtr (O * O) + 4 * n * rtr (O * O * pure u)) / (n : ℝ) ^ 2
    let c : ℝ := 1 / (n : ℝ)
    (O.PosSemidef → IsSubGamma (hayashiLaw n u) (fun v => rtr (O * gpsEst n v)) vpar c) ∧
      (O.IsHermitian →
        IsSubGamma (hayashiLaw n u) (fun v => rtr (O * gpsEst n v)) (2 * vpar) (2 * c)) := by sorry

end SpecBeyondKW
