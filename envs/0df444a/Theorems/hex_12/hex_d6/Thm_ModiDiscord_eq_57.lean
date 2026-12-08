-- Prove2me | Theorems.hex_12.hex_d6.Thm_ModiDiscord_eq_57
-- name    : ModiDiscord.eq_57
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:31.869246+00:00
-- url     : https://prove2.me/theorems/12d62d32-66f1-5508-a0aa-52c28d43e42b
-- title:
--   Sec. III.B.2, Eq. (57) — the Tsallis-2 one-way and zero-way deficits equal $\frac{d\log d}{d-1}\min\mathrm{tr}(\rho^2-\rho'^2)$, i.e. the geometric discord up to that constant
-- statement:
--   For every state $\rho_{AB}$ of total dimension $d=d_Ad_B\ge2$, with $S_2(\rho)=\log_2d\,\frac{1-\mathrm{tr}\rho^2}{1-d^{-1}}$:
--   $$\tilde\Delta_2=\min_{\{\Pi_a\}}S_2(\rho')-S_2(\rho)=\frac{d\log_2d}{d-1}\min_{\{\Pi_a\}}\mathrm{tr}(\rho^2-\rho'^2)=\frac{d\log_2d}{d-1}D_G^{\mathrm{CQ}}(\rho)$$
--   over one-sided rank-one projective measurements, and the same with two-sided measurements $\Pi_a\otimes\Pi_b$ and the geometric discord to classical-classical states.
--
--   Differences from the source:
--   - reading: 'in analogy to information deficit of Sec. II.B' the one-way and zero-way deficit for S_α, α = 2 → deficit2OneWay = inf over bases of A of S₂(ρ') − S₂(ρ); deficit2ZeroWay = inf over bases of A and of B; reason: the deficits of Eqs. (15), (18) with S replaced by S₂
--   - encoding: S_α normalised with 1 − d^{1−α} (d-level system) → hypothesis 2 ≤ d = card (A × B); reason: at d = 1 the normalisation 1 − d^{−1} vanishes and S₂ is undefined; only that case is excluded
--   - reading: 'The minimum is, up to a constant, given by the geometric discord Eq. (55)' → equality with d log₂ d/(d − 1) · geomDiscordCQ (resp. geomDiscordCC); reason: the constant is the one displayed in Eq. (57)
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. III.B.2, Eq. (57), p. 18

import Definitions.hex_76.hex_1e.Def_ModiDiscord_Distance

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Tsallis-2 information deficits, Eq. (57)** (Modi et al., arXiv:1112.6238v3, Sec. III.B.2,
p. 18). For every state `ρ_AB` of total dimension `d = d_A d_B ≥ 2`, with `S₂` the Tsallis entropy
of Eq. (56) at `α = 2`, the one-way deficit `Δ̃₂ = min_{Π_a} S₂(ρ') − S₂(ρ)` equals
`d log₂ d/(d − 1) · min tr(ρ² − ρ'²)` over one-sided rank-one projective measurements, which is
`d log₂ d/(d − 1)` times the geometric discord to classical-quantum states (Eq. (55)); likewise the
zero-way deficit over two-sided measurements `Π_a ⊗ Π_b` and the geometric discord to
classical-classical states. -/
theorem eq_57 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) (hd : 2 ≤ Fintype.card (A × B)) :
    deficit2OneWay ρ = (Fintype.card (A × B) : ℝ) * Real.logb 2 (Fintype.card (A × B)) /
        ((Fintype.card (A × B) : ℝ) - 1) * sInf {x : ℝ | ∃ e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A),
          x = (Matrix.trace (ρ ^ 2 - (dephaseA e ρ) ^ 2)).re} ∧
    deficit2OneWay ρ = (Fintype.card (A × B) : ℝ) * Real.logb 2 (Fintype.card (A × B)) /
        ((Fintype.card (A × B) : ℝ) - 1) * geomDiscordCQ ρ ∧
    deficit2ZeroWay ρ = (Fintype.card (A × B) : ℝ) * Real.logb 2 (Fintype.card (A × B)) /
        ((Fintype.card (A × B) : ℝ) - 1) * sInf {x : ℝ | ∃ (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)),
          x = (Matrix.trace (ρ ^ 2 - (dephaseAB e f ρ) ^ 2)).re} ∧
    deficit2ZeroWay ρ = (Fintype.card (A × B) : ℝ) * Real.logb 2 (Fintype.card (A × B)) /
        ((Fintype.card (A × B) : ℝ) - 1) * geomDiscordCC ρ := by sorry

end ModiDiscord
