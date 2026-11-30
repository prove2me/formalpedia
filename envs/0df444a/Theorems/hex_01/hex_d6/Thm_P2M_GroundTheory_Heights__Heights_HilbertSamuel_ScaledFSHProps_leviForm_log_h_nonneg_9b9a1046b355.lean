-- Prove2me | Theorems.hex_01.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_leviForm_log_h_nonneg_9b9a1046b355
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_leviForm_log_h_nonneg_9b9a1046b355
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:39.270022+00:00
-- url     : https://prove2.me/theorems/01d694c2-9030-5d2c-9610-899373b88019
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSHProps levi Form log h nonneg 9b9a1046b355: P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSHProps levi Form log h nonneg 9b9a10
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSHProps levi Form log h nonneg 9b9a1046b355 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSHProps levi Form log h nonneg 9b9a1046b355 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PScaledFSHProps.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PScaledFSHProps.lean#L33-L48

import Mathlib
import Definitions.hex_8a.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSHProps
import Definitions.hex_34.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PTorusInvLevi
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_6d.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSHProps
import Theorems.hex_db.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_isOpen_noZeroBlock_d982401b3f8e
import Theorems.hex_1a.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_leviForm_phi_nonneg_f9953347f1be
import Theorems.hex_63.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_levi_Phi_d5cfcffc1145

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi (sqSum)
open GroundTheory.Heights₂.Heights.Inter.TorusInvariantLevi (levi_Phi leviForm_phi_nonneg isOpen_noZeroBlock blk)
open GroundTheory.Heights₂.Heights.HilbertSamuel.ScaledFSHProps
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_leviForm_log_h_nonneg_9b9a1046b355 {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) (w : (Σ k, ι k) → ℂ) :
    0 ≤ leviForm (fun y => Real.log ((scaledFSH ι).h y)) z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ScaledFSHProps».«leviForm_log_h_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_leviForm_log_h_nonneg_9b9a1046b355
