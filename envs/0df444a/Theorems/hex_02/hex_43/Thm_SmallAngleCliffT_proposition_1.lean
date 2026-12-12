-- Prove2me | Theorems.hex_02.hex_43.Thm_SmallAngleCliffT_proposition_1
-- name    : SmallAngleCliffT.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:48.478555+00:00
-- url     : https://prove2.me/theorems/0243127a-2b74-5a88-9297-11bbd20ff72a
-- title:
--   Proposition 1 (comparison to Kliuchnikov et al., under-rotation $=\mathbb 1$): $p/p'=1-O(\theta^2)+O(p)$ and $\lambda-1=\varepsilon_\diamond-O(\theta^2)$
-- statement:
--   Fix the under-rotation as the identity. For a target angle $\theta$ and an over-rotation $U\in SU(2)$ with top-left entry $u=re^{i\varphi}$, let $p=\dfrac{\sin2\theta}{r^2\sin2\varphi}$ be the quasi-probability of the twirled over-rotation and $\lambda=|p|+|c_I|+2|c_X|+|c_Z|$ the sampling overhead of the quasi-probability method of Section V, and let $p'=\dfrac{\sin2\theta}{\sin2\theta+r^2\sin(2(\varphi-\theta))}$ be the probability of the over-rotation and $\varepsilon_\diamond=\|p'\mathcal T_U+(1-p')\,\mathrm{id}-\mathcal Z_\theta\|_\diamond$ the diamond-norm error of the mixed approximation of [19, Appendix C]. Then:
--
--   1. (F1) $p/p'=1-O(\theta^2)+O(p)$: there are constants $C_1,C_2$ such that $\left|\dfrac{p}{p'}-1\right|\le C_1\theta^2+C_2\,p$ for all $0<\theta<\varphi<\pi/4$ and $0<r\le1$.
--   2. (F2) $\lambda-1=\varepsilon_\diamond-O(\theta^2)$: for every over-rotation $U\in SU(2)$ with $U_{00}=re^{i\varphi}$, $r>0$, $0<\varphi<\pi/4$, held fixed, $(\lambda-1)-\varepsilon_\diamond=O(\theta^2)$ as $\theta\to0^+$.
--
--   The quasi-probability scheme and the probabilistic scheme of Kliuchnikov et al. with the identity as under-rotation are thus nearly equivalent: $p\approx p'$ and $\lambda-1\approx\varepsilon_\diamond$ when $\lambda-1\gg\theta^2$. That informal gloss ("That is, in the regime $\lambda-1\gg\theta^2$ … $p\approx p'$ and $\lambda-1\approx\varepsilon_\diamond$") has no quantifiers and is not formalized.
--
--   Differences from the source:
--   - reading: (F1) p/p′ = 1 − O(θ²) + O(p), no quantifiers → ∃ C₁ C₂, ∀ 0 < θ < φ < π/4, 0 < r ≤ 1, |p/p′ − 1| ≤ C₁θ² + C₂p (constants uniform over the whole domain); reason: the strongest standard reading of the O-terms; the proof's identity (F8) p/p′ = cos 2θ + p(1 − r² cos 2φ) makes it true
--   - reading: (F2) λ − 1 = ε⋄ − O(θ²), no quantifiers → for each fixed over-rotation U (so fixed r, φ), (λ − 1) − ε⋄ = O(θ²) as θ → 0⁺; reason: the bound uniform in (r, φ) is false: at θ = 0.01, φ = 0.5, r = 0.01, ((λ − 1) − ε⋄)/θ² ≈ 4.7·10⁶, and it is unbounded as r → 0 at fixed θ
--   - reading: the informal gloss "That is, in the regime λ − 1 ≫ θ² … p ≈ p′ and λ − 1 ≈ ε⋄" → not formalized; reason: it has no quantifiers and restates (F1)-(F2)
--   - encoding: ε⋄ = ‖Z̃θ − Zθ‖⋄ with sup over reference dimensions n and density operators → the published unhalved diamond norm (reference of dimension 2, inputs of trace norm ≤ 1, full trace norm); reason: for the Hermiticity-preserving difference of two channels both suprema are equal, and the normalisation (no factor 1/2) is that of Eq. (F13)
--   - encoding: coefficients of an over-rotation with u = r e^{iφ} in (F1) → real parameters r, φ with 0 < r ≤ 1; reason: p and p′ depend on U only through (r, φ); r = |u| ≤ 1 for SU(2), and r > 0 only excludes r = 0, where p is undefined
--   - encoding: R_Z(θ) = e^{iθZ} → diag(e^{iθ}, e^{−iθ}); reason: Z = diag(1, −1), so the two matrices are equal
-- source:
--   Bothe, Sünderhauf, Witham, Campbell, Blunt, arXiv:2605.31544v2, Proposition 1, p. 38

import Mathlib
import Definitions.hex_bd.hex_b0.Def_SmallAngleCliffT_Basic
import Definitions.hex_48.hex_a3.Def_SmallAngleCliffT_Coefficients
import Definitions.hex_fe.hex_72.Def_SmallAngleCliffT_MixedApprox

set_option autoImplicit false

open Filter Asymptotics Topology

namespace SmallAngleCliffT

/-- Proposition 1 (arXiv:2605.31544v2, Appendix F, p. 38): comparison with the mixed approximation
of Kliuchnikov et al. when the under-rotation is the identity. Here `p = quasiP` is the
quasi-probability of the twirled over-rotation (Eq. (40)), `λ = lam` the sampling overhead of the
quasi-probability method (Eq. (41)), `p′ = mixedP` the probability of the over-rotation in the mixed
approximation (Eq. (F4)), and `ε_⋄ = epsDiamond` the diamond-norm error of that approximation
(Eq. (6)).
* (F1) `p/p′ = 1 − O(θ²) + O(p)`, uniformly: there are constants `C₁, C₂` with
  `|p/p′ − 1| ≤ C₁ θ² + C₂ p` for all `0 < θ < φ < π/4` and `0 < r ≤ 1`.
* (F2) `λ − 1 = ε_⋄ − O(θ²)` for every fixed over-rotation `U ∈ SU(2)` with top-left entry
  `r e^{iφ}`, `r > 0`, `0 < φ < π/4`: `(λ − 1) − ε_⋄ = O(θ²)` as `θ → 0⁺`. -/
theorem proposition_1 :
    (∃ C₁ C₂ : ℝ, ∀ θ φ r : ℝ, 0 < θ → θ < φ → φ < Real.pi / 4 → 0 < r → r ≤ 1 →
      |quasiP θ r φ / mixedP θ r φ - 1| ≤ C₁ * θ ^ 2 + C₂ * quasiP θ r φ) ∧
    (∀ (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (r φ : ℝ),
      (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) →
      0 < r → 0 < φ → φ < Real.pi / 4 →
      (fun θ : ℝ => (lam θ r φ - 1) - epsDiamond θ U r φ) =O[𝓝[>] 0] (fun θ : ℝ => θ ^ 2)) := by sorry

end SmallAngleCliffT
