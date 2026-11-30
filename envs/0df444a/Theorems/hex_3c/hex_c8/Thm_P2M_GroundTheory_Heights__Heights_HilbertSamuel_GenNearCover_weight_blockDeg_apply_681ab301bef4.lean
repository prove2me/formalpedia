-- Prove2me | Theorems.hex_3c.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_weight_blockDeg_apply_681ab301bef4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_weight_blockDeg_apply_681ab301bef4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:41.07199+00:00
-- url     : https://prove2.me/theorems/3cc8590c-d28c-502e-be73-7372a65d3a6e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover weight block Deg apply 681ab301bef4: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover weight block Deg apply 681ab301
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover weight block Deg apply 681ab301bef4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover weight block Deg apply 681ab301bef4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean#L24-L31

import Mathlib
import Definitions.hex_06.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearCover
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_03.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearCover
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {S : Type*} [CommRing S] {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*}
  [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_weight_blockDeg_apply_681ab301bef4 [∀ k, Fintype (ι k)] (m : (Σ k, ι k) →₀ ℕ) (k : K) :
    Finsupp.weight (blockDeg (ι := ι)) m k = ∑ i, m ⟨k, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearCover».«weight_blockDeg_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_weight_blockDeg_apply_681ab301bef4
