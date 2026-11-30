-- Prove2me | Theorems.hex_0f.hex_a8.Thm_EthierKurtz_K2aux_int_split
-- name    : EthierKurtz.K2aux.int_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:30:42.80649+00:00
-- url     : https://prove2.me/theorems/0fa83395-7c78-57a0-80b7-d3703315eb42
-- title:
--   Splitting an expectation with one non-measurable summand
-- statement:
--   Let $P$ be a probability measure. Let $g$ be integrable, let $T\ge0$ be measurable and integrable, and let $J:\Omega\to[0,\infty]$ be an arbitrary, possibly non-measurable, function with finite lower integral. If $c\ge0$ and
--
--   $$
--   |g(\omega)|\le T(\omega)+c\,J(\omega)\qquad\text{for all }\omega,
--   $$
--
--   then
--
--   $$
--   \int|g|\,dP\le\int T\,dP+c\int J\,dP .
--   $$
--
--   This is the splitting rule for expectations with exactly one non-measurable summand. It is needed because the lower integral is additive only when all but one summand is measurable.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 7, Theorem 4.1 (proof of the localized generator identity, pp. 354-356)

import Mathlib
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

theorem int_split {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g Tm : Ω → ℝ}
    (hg : Integrable g P) (hTm : Integrable Tm P) (hTmm : Measurable Tm) (hT0 : ∀ w, 0 ≤ Tm w)
    (J : Ω → ℝ≥0∞) (hJ : ∫⁻ w, J w ∂P ≠ ∞) (c : ℝ) (hc : 0 ≤ c)
    (hle : ∀ w, |g w| ≤ Tm w + c * (J w).toReal) :
    ∫ w, |g w| ∂P ≤ ∫ w, Tm w ∂P + c * (∫⁻ w, J w ∂P).toReal := by sorry
