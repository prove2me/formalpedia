-- Prove2me | Theorems.hex_38.hex_44.Thm_EntanglementCost_noisy_channel
-- name    : EntanglementCost.noisy_channel
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-13T17:33:16.362422+00:00
-- url     : https://prove2.me/theorems/38447fbf-26e6-5eb9-a097-9f04ba6f8e39
-- title:
--   Noisy readouts of a local bit increase entanglement cost
-- statement:
--   Let $\Delta=E_C(\rho)+E_C(\sigma)-E_C(\rho\otimes\sigma)>0$ and $a=\max\{E_C(\rho),E_C(\sigma)\}$. There is a single state $\omega$ with a fair classical bit held by Alice. Suppose Alice applies any classical channel to this bit and keeps the bit. For each outcome with likelihoods $p,q$ given the two bit values and $p+q>0$, the conditional state satisfies
--   $$E_C(\omega_y)-E_C(\omega)\ge\frac{\Delta}{50\ln(1+2a/\Delta)}\left(\frac{2q}{p+q}-1\right)^2.$$
--   The unnormalized output has weights $p/2$ and $q/2$ on the tagged sectors. For every finite output alphabet, discarding the report recovers $\omega$ exactly. Here $E_C$ is regularized entanglement of formation, in bits.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorem 8, p. 11, equation (11).

import Definitions.hex_fc.hex_2c.Def_ECFlags

open EntanglementCost Nonadditivity Entropy Set Real

theorem EntanglementCost.noisy_channel (ρ σ : PairState) (h : 0 < saving ρ σ) :
    ∃ ω : BitState,
      (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 0 < p+q →
        saving ρ σ / (50 * log (1 + 2 * max (cost ρ.state) (cost σ.state) / saving ρ σ)) *
          (2*(q/(p+q))-1)^2 ≤ cost (ω.conditioned p q) - cost ω.input) ∧
      (∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        (((p+q)/2 : ℝ) : ℂ) • (ω.conditioned p q).matrix =
          ((p/2 : ℝ) : ℂ) • (joint (tag false) ω.left).matrix +
          ((q/2 : ℝ) : ℂ) • (joint (tag true) ω.right).matrix) ∧
      ∀ {I : Type} [Fintype I] (p q : I → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
        ∑ i, p i = 1 → ∑ i, q i = 1 →
          ∑ i, (((p i+q i)/2 : ℝ) : ℂ) • (ω.conditioned (p i) (q i)).matrix = ω.input.matrix := by sorry
