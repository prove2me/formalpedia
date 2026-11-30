-- Prove2me | Theorems.hex_2c.hex_28.Thm_GlobalTheory_T_multihomogeneous_value_well_defined
-- name    : GlobalTheory.T.multihomogeneous_value_well_defined
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:18:47.743865+00:00
-- url     : https://prove2.me/theorems/2c283ba0-22fd-5876-8a6f-dd28e9332fbf
-- title:
--   T: multihomogeneous value well defined
-- statement:
--   The T construction uses the multihomogeneous value well defined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MultihomogeneousValueWellDefinedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MultihomogeneousValueWellDefinedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_53.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousValueWellDefined
import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_b0.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousValueWellDefinedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.multihomogeneous_value_well_defined : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (𝕜 : Type) [Field 𝕜] (a : K → ℤ) (s : Ω) (z : (Σ k, ι k) → 𝕜) (w : 𝕜), z ∈ ptsOver 𝕜 (mCoordIdeal y) → HasVal y a s z w → (∀ (dg dh : K → ℕ) (g h : MRing ι), IsMultiHomog g dg → IsMultiHomog h dh → (∀ k, (dg k : ℤ) = dh k + a k) → aeval y g = s * aeval y h → aeval z g = w * aeval z h) ∧ ∀ w', HasVal y a s z w' → w' = w := by sorry
