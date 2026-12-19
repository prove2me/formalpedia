-- Prove2me | Theorems.hex_04.hex_d8.Thm_AutobidInapprox_label_gadget_arith
-- name    : AutobidInapprox.label_gadget_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:31:41.849918+00:00
-- url     : https://prove2.me/theorems/04d86365-4c2f-56fa-a6e1-836a3ac8d694
-- title:
--   Computations in the proof of Lemma 3.6 (label assignment gadget)
-- statement:
--   These are the two computations in the proof of [Lemma 3.6](p2m:theorem/1eebe145-d222-57bc-ba0a-20c6e7a814bd) (label assignment gadget; Section A.2, p. 26). Throughout, $\sigma=|\Sigma|\ge0$ is the alphabet size, $M\ge1$ is the top value, $K>0$, and $\eta>0$ is the scaling factor.
--
--   1. **Case $\max_\sigma m_{u,\sigma}<M$.** All multipliers are equal to a common value $m_u$ and every RoS constraint binds. Then the total value equals the total payment, $\eta(M\sigma+K)=\eta(\sigma m_u+Km_u)$, so
--   $$m_u=\frac{M\sigma+K}{\sigma+K}\ \le\ 1+\frac{M\sigma}{K},$$
--   which is close to $1$ when $K\gg M$.
--
--   2. **Case $\max_\sigma m_{u,\sigma}=M$.** The autobidder obtaining item $\sigma+1$ gets total value at most $M+\sigma+K$ and pays at least $K\bar m$, where $\bar m$ is the second-highest multiplier. Its RoS constraint $K\bar m\le M+\sigma+K$ gives
--   $$\bar m\ \le\ 1+\frac{M+\sigma}{K}.$$
--
--   These two bounds are the two alternatives of Lemma 3.6.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section A.2 (p. 26), proof of Lemma 3.6: 'eta(M|Sigma|+K) = eta(|Sigma| m_u + K m_u) => m_u = (M|Sigma|+K)/(|Sigma|+K)' and 'the second highest multiplier must be at most 1+(M+|Sigma|)/K'

import Mathlib
noncomputable section

namespace AutobidInapprox
/-- **The two computations in the proof of Lemma 3.6** (arXiv:2602.09110v1, Section A.2, p. 26),
for the label assignment gadget with alphabet size `σ = |Σ|`, top value `M ≥ 1`, and `K > 0`.
1. If all multipliers equal `m_u` and the RoS constraints bind, `η(Mσ + K) = η(σ m_u + K m_u)` with
   `η > 0`; then `m_u = (Mσ + K)/(σ + K)`, which is at most `1 + Mσ/K` (so `≈ 1` when `K ≫ M`).
2. If the autobidder obtaining item `σ + 1` gets total value at most `M + σ + K` and pays at least
   `K m̄` with `m̄` the second highest multiplier, its RoS constraint forces
   `m̄ ≤ 1 + (M + σ)/K`. -/
theorem label_gadget_arith (σ M K η mu mbar : ℝ) (hσ : 0 ≤ σ) (hM : 1 ≤ M) (hK : 0 < K)
    (hη : 0 < η) :
    (η * (M * σ + K) = η * (σ * mu + K * mu) →
      mu = (M * σ + K) / (σ + K) ∧ mu ≤ 1 + M * σ / K) ∧
    (K * mbar ≤ M + σ + K → mbar ≤ 1 + (M + σ) / K) := by
  sorry
end AutobidInapprox
