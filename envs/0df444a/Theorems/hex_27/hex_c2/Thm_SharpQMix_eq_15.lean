-- Prove2me | Theorems.hex_27.hex_c2.Thm_SharpQMix_eq_15
-- name    : SharpQMix.eq_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:58.707765+00:00
-- url     : https://prove2.me/theorems/27c2f0fb-a398-53d9-9146-470542464961
-- title:
--   Eq. (15) — $\|[\sigma,P_t]\|_1\le\min\{1,t^{-1}\}$
-- statement:
--   Let $\rho,\sigma$ be density matrices on a finite-dimensional complex Hilbert space and $P_t=\{\rho>t\sigma\}$. Then for every $t>0$
--
--   $$
--   \|[\sigma,P_t]\|_1\le\min\{1,t^{-1}\}.
--   $$
--
--   Integrated against the weight in (8), the two branches of this bound produce exactly the two terms $-q\log q$ and $-p\log p$ of the binary entropy.
--
--   Differences from the source:
--   - generalization: $\sigma>0$ (standing in the paragraph, 'temporarily assume') → $\sigma$ any density matrix; reason: the argument uses only Lemma 1 and $[\rho-t\sigma,P_t]=0$, which need no invertibility; the Lean statement specializes to the source for $\sigma>0$
--   - encoding: trace norm $\|\cdot\|_1$ of a matrix → the published `WildeQIT.traceNorm` $\operatorname{Re}\operatorname{Tr}\sqrt{X^*X}$; reason: it is the sum of the singular values; same value on every matrix
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Eq. (15), p. 2 (PDF p. 2)

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

open Matrix
open scoped ComplexOrder

namespace SharpQMix

/-- **Eq. (15)** (arXiv:2609.39814v1, p. 2). For density matrices `ρ, σ` on a finite-dimensional
space and `P_t = {ρ > tσ}`, `‖[σ, P_t]‖₁ ≤ min{1, t⁻¹}` for every `t > 0`. -/
theorem eq_15 {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) (t : ℝ) (ht : 0 < t) :
    WildeQIT.traceNorm (comm σ (layerProj ρ σ t)) ≤ min 1 t⁻¹ := by sorry

end SharpQMix
