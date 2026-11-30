-- Prove2me | Theorems.hex_1a.hex_d7.Thm_ZCDPtoGDP_Sharp_Aux_conversion
-- name    : ZCDPtoGDP.Sharp.Aux.conversion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:09.145751+00:00
-- url     : https://prove2.me/theorems/1ad7c967-80b7-5390-b908-dac5e56242ea
-- title:
--   Every $\rho$-zCDP mechanism is $\mu_{\mathrm{zCDP}}(\rho)$-GDP
-- statement:
--   Let $\rho\ge0$ and let $t\ge0$ satisfy $t\tanh(t/2)=\rho$. Let $M$ be a Markov kernel from a measurable space $X$ to a measurable space $\Omega$, and let $\sim$ be a symmetric neighbouring relation on $X$. If $M$ is $\rho$-zCDP, i.e. $D_\eta(M(x)\|M(x'))\le\rho\eta$ for all $x\sim x'$ and all $\eta>1$, then $M$ is $\mu$-GDP with
--   $$\mu=2\Phi^{-1}(\sigma(t)),$$
--   that is, $T(M(x),M(x'))(\alpha)\ge G_\mu(\alpha)$ for all $x\sim x'$ and all $\alpha\in[0,1]$.
--
--   This is the universal-conversion clause of Theorem 6 (Sharp zCDP-to-GDP conversion).
-- source:
--   Chen, Pandey, Awan, Optimal Conversion from Zero-Concentrated to Gaussian Differential Privacy, STOC 2027 submission #235, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/235.pdf, Theorem 6, p. 6, proof pp. 21–22 (universal conversion clause)

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZCDPtoGDP.Sharp.Aux
open ZCDPtoGDP.Sharp

universe u v

theorem conversion (ρ t : ℝ) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hρt : t * Real.tanh (t / 2) = ρ)
    {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω]
    (adj : X → X → Prop) (hsymm : ∀ x x', adj x x' → adj x' x)
    (M : Kernel X Ω) [IsMarkovKernel M] (hM : IsZCDP adj M ρ) :
    IsGDP adj M (2 * stdNormalQuantile (Real.sigmoid t)) := by sorry

end ZCDPtoGDP.Sharp.Aux
