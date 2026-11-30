-- Prove2me | Theorems.hex_36.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_ptsIntegral_eq_zero_be9c50b0b24a
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_ptsIntegral_eq_zero_be9c50b0b24a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:53:08.477328+00:00
-- url     : https://prove2.me/theorems/36cd727a-0fe3-59ab-9682-d8ab33158d04
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow pts Integral eq zero be9c50b0b24a: P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow pts Integral eq zero be9c50b0b24a
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow pts Integral eq zero be9c50b0b24a construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow pts Integral eq zero be9c50b0b24a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L61-L73

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_ptsIntegral_eq_zero_be9c50b0b24a {e : ℕ} (P : Ideal (MRing ι)) (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ)
    (g : ((Σ k, ι k) → ℂ) → ℝ) (hg : ∀ z ∈ mcPts P, g z = 0) : ptsIntegral P φ g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FsInvPow».«ptsIntegral_eq_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_ptsIntegral_eq_zero_be9c50b0b24a
