-- Prove2me | Theorems.hex_3f.hex_2a.Thm_HopfieldPSpin_ShatteringAux_analytic_inputs
-- name    : HopfieldPSpin.ShatteringAux.analytic_inputs
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:19:07.507164+00:00
-- url     : https://prove2.me/theorems/3f2a0250-2ba2-507c-87af-aaef28821a46
-- title:
--   Analytic inputs for shattering: free energy, Laplace estimates, entropy bound
-- statement:
--   This isolates the analytic hypotheses needed for the shattering theorem
--   (Theorem 2.2 of Kızıldağ–Şahin, *Hopfield Model with p-spin Interactions*,
--   STOC 2027 submission), leaving the finite combinatorial assembly to the parent.
--
--   For every α > 0 and ε ∈ (0, 1), there is p₀ such that for every p ≥ p₀, every
--   storage sequence M with M_n / n^{p−1} → α, either pattern law (Gaussian or
--   Rademacher), and every β with (1+ε)√(2 log p / p) ≤ β ≤ (1−ε)√(2 log 2),
--   we have: (i) convergence in probability of n⁻¹ log Z_n(β) to log 2 + β²/2;
--   (ii) the one-replica Laplace estimate (4.23) uniformly over all σ and all
--   |s| ≤ 2β; (iii) the two-replica estimate (4.24) uniformly over all σ, τ and
--   |s| ≤ 2β; and (iv) the binary entropy bound h(r_p) < log 2 − β²/2 where
--   r_p = 1/(2p^{1+ε/4}). These are the analytic estimates in §4.6 of the
--   manuscript, restated as a single conjunction; the grouping is a formalization
--   aid and is not a verbatim quotation from the paper. The estimates themselves
--   are the remaining research content and this theorem is therefore Open.
-- source:
--   Kızıldağ, Şahin, Hopfield Model with p-spin Interactions: Shattering, Disorder Chaos and Sampling Hardness, STOC 2027 submission, Theorem 2.2 (p. 6) and its proof in §4.6 (p. 36); hypotheses (4.23)–(4.24) and the free-energy convergence n⁻¹ log Z_n → log 2 + β²/2. The conjunction statement is a formalization aid grouping those hypotheses, not verbatim.

import Mathlib
import Definitions.hex_9e.hex_8c.Def_HopfieldPSpin_Shattering_Model
import Definitions.hex_0c.hex_97.Def_HopfieldPSpin_Shattering_Entropy
import Definitions.hex_36.hex_14.Def_HopfieldPSpin_Shattering_Shattered

set_option autoImplicit false

namespace HopfieldPSpin.ShatteringAux

open MeasureTheory Filter Topology
open HopfieldPSpin.Shattering

/-- The analytic heart of Theorem 2.2: free-energy convergence, uniform one- and
two-replica Laplace estimates on [-2β, 2β], and the entropy bound on r_p. -/
theorem analytic_inputs (α : ℝ) (hα : 0 < α) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ M : ℕ → ℕ, StorageCondition p M α →
      ∀ law : PatternLaw, ∀ β : ℝ,
        (1 + ε) * Real.sqrt (2 * Real.log p / p) ≤ β →
        β ≤ (1 - ε) * Real.sqrt (2 * Real.log 2) →
        FreeEnergyConverges p M law β ∧
        LaplaceOne p M law (Set.Icc (-(2 * β)) (2 * β)) ∧
        LaplaceTwo p M law (Set.Icc (-(2 * β)) (2 * β)) ∧
        Real.binEntropy (radiusR ε p) < Real.log 2 - β ^ 2 / 2 := by sorry

end HopfieldPSpin.ShatteringAux
