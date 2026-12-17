-- Prove2me | Theorems.hex_30.hex_6a.Thm_PrivPrivSPA_priority_signal_law
-- name    : PrivPrivSPA.priority_signal_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:03:18.982731+00:00
-- url     : https://prove2.me/theorems/306aa736-7d0d-5072-8d7d-a9cbc959a202
-- title:
--   Independent signals with a single distinguished high signal
-- statement:
--   Start with independent uniform signals on $(a,b)$. With probability $p$, replace bidder $k$’s signal by $c>b$. The resulting signal law is a product: only $k$’s marginal changes, to $(1-p)U(a,b)+p\delta_c$. On the replacement branch the second price has expectation $$\mathbb E[\max_{j\ne k}s_j].$$ The ordinary winner regions have a unique winner almost surely.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Appendix C, proof of Theorem 5.1, pp. 31–32. Continuous ordinary-signal adaptation of the distinguished high-signal construction.

import Definitions.hex_31.hex_c2.Def_PrivPrivSPA_Auction
import Theorems.hex_7f.hex_03.Thm_PrivPrivSPA_average_phiWin
open MeasureTheory ProbabilityTheory PrivPrivSPA
open MeasureTheory.Measure
open scoped ENNReal
variable {N : ℕ}

theorem PrivPrivSPA.priority_signal_law {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (a b c p : ℝ) (hab : a < b)
    (hbc : b < c) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let U := uniformIoo a b
    let μ := Measure.pi (fun _ : Fin N => U)
    let ν := μ.map (fun s => Function.update s k c)
    let Ψ := ENNReal.ofReal (1-p) • μ + ENNReal.ofReal p • ν
    IsProbabilityMeasure ν ∧ IsProbabilityMeasure Ψ ∧
    Ψ = Measure.pi (fun j => if j=k then ENNReal.ofReal (1-p) • U + ENNReal.ofReal p • Measure.dirac c else U) ∧
    (∀ᵐ s ∂ν, s k = c ∧ ∀ j ≠ k, s j ∈ Set.Ioo a b) ∧
    (∀ i : Fin N, ∀ᵐ s ∂phiWin a b i, s ∈ shat a b i) ∧
    (∫ s, secmax s ∂ν) = ∫ s, ⨆ j : {j : Fin N // j ≠ k}, s j ∂μ := by sorry
