-- Prove2me | Theorems.hex_48.hex_af.Thm_BipartiteQS_SpectraKron_theorem_2_13
-- name    : BipartiteQS.SpectraKron.theorem_2_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:26:06.419113+00:00
-- url     : https://prove2.me/theorems/48af3f8c-2a63-542c-80d8-4517ce385983
-- title:
--   Theorem 2.13 (Spectrum Estimation) — $\operatorname{Tr}P_\lambda\rho^{\otimes k}\le(k+1)^{d(d-1)/2}\,2^{-kD(\bar\lambda\|r)}$
-- statement:
--   Let $\rho$ be a density operator on $\mathbb C^d$ with spectrum $r=\operatorname{Spec}\rho$ (eigenvalues in nonincreasing order), let $k\ge0$, and let $P_\lambda$ be the projection onto $U_\lambda\otimes V_\lambda\subset(\mathbb C^d)^{\otimes k}$ in the Schur–Weyl decomposition, for a Young frame $\lambda\vdash(k,d)$. Then
--   $$\operatorname{Tr}P_\lambda\rho^{\otimes k}\le(k+1)^{d(d-1)/2}\,2^{-kD(\bar\lambda\|r)},$$
--   where $\bar\lambda=\lambda/k$ and $D(\cdot\|\cdot)$ is the Kullback–Leibler distance in bits (with $D=+\infty$, and the bound $0$, when $\bar\lambda_i>0=r_i$ for some $i$).
--
--   Differences from the source:
--   - reading: exp(−kD(λ̄‖r)) with D the Kullback–Leibler distance, logarithms to base 2 (p. xviii, p. xx) → 2^{−k D(λ̄‖r)} with D in bits (equivalently e^{−k D} with D in nats); reason: the exponential must match the base of D; the proof's last step (multinomial (k; λ) ∏ r_i^{λ_i} ≤ 2^{−kD(λ̄‖r)}, via (k; λ) ≤ 2^{kH(λ̄)}) gives exactly 2^{−kD} for D in bits, and e^{−kD} with D in bits is false for large k (Tr P_λ ρ^{⊗k} decays at rate 2^{−kD}, slower than e^{−kD} when D > 0)
--   - encoding: λ ⊢ k any frame; D(λ̄‖r) = +∞ allowed (λ̄_i > 0 = r_i) → λ ⊢ (k, d) (published Partition d k); D valued in [−∞, ∞] with +∞ giving the bound 0; reason: P_λ = 0 on (ℂ^d)^{⊗k} for frames with more than d rows; same instances
--   - encoding: Tr P_λ ρ^{⊗k} ≤ … (real numbers) → ENNReal.ofReal (Re Tr P_λ ρ^{⊗k}) ≤ … in [0, ∞]; reason: the trace is real and nonnegative, so ENNReal.ofReal loses nothing; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.13, p. 46

import Mathlib
import Definitions.hex_51.hex_0e.Def_BipartiteQS_SpectraKron_Basic

namespace BipartiteQS.SpectraKron

open scoped ENNReal
open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

/-- Theorem 2.13 (Spectrum Estimation), p. 46: let `ρ` be a density operator on `ℂ^d` with
spectrum `r = Spec ρ` (`IsSpectrumOf ρ r`: `r` nonincreasing, a probability vector, and
`ρ = U diag(r) U†`), and let `P_λ` be the projection onto `U_λ ⊗ V_λ ⊂ (ℂ^d)^{⊗k}` for a frame
`λ ⊢ (k, d)`. Then `Tr P_λ ρ^{⊗k} ≤ (k + 1)^{d(d−1)/2} 2^{−k D(λ̄‖r)}`, with `D` the
Kullback–Leibler distance in bits (so `2^{−kD}` is the exponential paired with it; `+∞` values of
`D` give the bound `0`). -/
theorem theorem_2_13 {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℝ)
    (hr : IsSpectrumOf ρ r) (k : ℕ) (lam : Partition d k) :
    ENNReal.ofReal (effectProb (isotypicProjector lam) (piKron k ρ)) ≤
      ((k : ℝ≥0∞) + 1) ^ ((d : ℝ) * ((d : ℝ) - 1) / 2) *
        pow2 (-((k : EReal) * FlexRigidity.klDiv (youngFrac lam) r)) := by sorry

end BipartiteQS.SpectraKron
