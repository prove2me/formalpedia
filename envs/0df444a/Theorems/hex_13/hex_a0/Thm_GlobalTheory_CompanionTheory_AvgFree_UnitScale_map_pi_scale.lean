-- Prove2me | Theorems.hex_13.hex_a0.Thm_GlobalTheory_CompanionTheory_AvgFree_UnitScale_map_pi_scale
-- name    : GlobalTheory.CompanionTheory.AvgFree.UnitScale.map_pi_scale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:26.74667+00:00
-- url     : https://prove2.me/theorems/13a0ad5b-b78e-5a2f-9ec2-43a91e9486fc
-- title:
--   Unit Scale: map pi scale
-- statement:
--   The Unit Scale construction uses the map pi scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingVolumeByUnit.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingVolumeByUnit.lean#L12-L17

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_84.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapPiScale
import Definitions.hex_bb.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingVolumeByUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c1.hex_e8.Thm_UpperTheory_Reformulated_B_MapPiScale_map_pi_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.UnitScale

theorem GlobalTheory.CompanionTheory.AvgFree.UnitScale.map_pi_scale {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (g : ∀ i, α i → α i) (hg : ∀ i, Measurable (g i))
    (c : ι → ℝ≥0∞) (hc0 : ∀ i, c i ≠ 0) (hct : ∀ i, c i ≠ ⊤)
    (h : ∀ i, (μ i).map (g i) = c i • μ i) :
    (Measure.pi μ).map (fun x i => g i (x i)) = (∏ i, c i) • Measure.pi μ := by sorry
