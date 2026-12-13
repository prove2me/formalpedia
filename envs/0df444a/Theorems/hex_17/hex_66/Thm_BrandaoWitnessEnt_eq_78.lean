-- Prove2me | Theorems.hex_17.hex_66.Thm_BrandaoWitnessEnt_eq_78
-- name    : BrandaoWitnessEnt.eq_78
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:47:48.591747+00:00
-- url     : https://prove2.me/theorems/17661fa4-3a4d-5427-9886-b8c9bde470c7
-- title:
--   Eq. (78) — $H\big((1+\sqrt{1-4c_1^2c_2^2})/2\big)\le-\sum_ic_i^2\log c_i^2$
-- statement:
--   Let $d\ge2$ and let $c_1\ge c_2\ge\dots\ge c_d\ge0$ with $\sum_ic_i^2=1$. With $H(x)=-x\log x-(1-x)\log(1-x)$,
--   $$H\Big(\frac{1+\sqrt{1-4c_1^2c_2^2}}{2}\Big)\le-\sum_{i=1}^dc_i^2\log c_i^2 .$$
--
--   Differences from the source:
--   - reading: log (base not stated) → natural logarithm on both sides; reason: the inequality is invariant under a change of base
--   - encoding: c₁, c₂ → c 0, c 1 (0-based indices), d ≥ 2; reason: c₂ must exist
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (78), p. 13

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (78)** (p. 13). For `d ≥ 2` and Schmidt coefficients `c₁ ≥ … ≥ c_d ≥ 0` with
`Σ_i c_i² = 1`: `H((1 + √(1 − 4c₁²c₂²))/2) ≤ −Σ_i c_i² log c_i²`, `H` the binary entropy (natural
logarithm on both sides). Indices are 0-based: `c₁ = c 0`, `c₂ = c 1`. -/
theorem eq_78 (d : ℕ) (hd : 2 ≤ d) (c : Fin d → ℝ) (hanti : Antitone c) (hc : ∀ i, 0 ≤ c i)
    (hsum : ∑ i, c i ^ 2 = 1) :
    Real.binEntropy ((1 + Real.sqrt (1 - 4 * c ⟨0, by omega⟩ ^ 2 * c ⟨1, by omega⟩ ^ 2)) / 2) ≤
      ∑ i, Real.negMulLog (c i ^ 2) := by sorry

end BrandaoWitnessEnt
