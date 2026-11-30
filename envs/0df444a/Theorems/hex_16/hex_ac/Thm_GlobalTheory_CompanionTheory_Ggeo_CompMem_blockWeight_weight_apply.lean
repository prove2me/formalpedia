-- Prove2me | Theorems.hex_16.hex_ac.Thm_GlobalTheory_CompanionTheory_Ggeo_CompMem_blockWeight_weight_apply
-- name    : GlobalTheory.CompanionTheory.Ggeo.CompMem.blockWeight_weight_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:53.966975+00:00
-- url     : https://prove2.me/theorems/16ac25df-dd0a-520f-a408-8ac46baf7a01
-- title:
--   Comp Mem: block Weight weight apply
-- statement:
--   The Comp Mem construction uses the block Weight weight apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultihomogIdealEquivalence.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultihomogIdealEquivalence.lean#L9-L17

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_15.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogIdealEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.CompMem

theorem GlobalTheory.CompanionTheory.Ggeo.CompMem.blockWeight_weight_apply {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (m : (Σ k, ι k) →₀ ℕ) (k : K) :
    Finsupp.weight (GroundTheory.Heights₂.Heights.NumbersDVR.blockWeight ι) m k = ∑ i, m ⟨k, i⟩ := by sorry
