-- Prove2me | Theorems.hex_10.hex_39.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_maDensity_const_mul_d8f9af232935
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_maDensity_const_mul_d8f9af232935
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:48.078139+00:00
-- url     : https://prove2.me/theorems/1039a81a-1e6a-5261-bb17-fd053872a21a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope ma Density const mul d8f9af232935: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope ma Density const mul d8f9
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope ma Density const mul d8f9af232935 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope ma Density const mul d8f9af232935 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L54-L58

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_maDensity_const_mul_d8f9af232935 {D : ℕ} (c : ℝ) (φ : Fin D → (Fin D → ℂ) → ℝ) (z : Fin D → ℂ) :
    maDensity (fun k y => c * φ k y) z = c ^ D * maDensity φ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«maDensity_const_mul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_maDensity_const_mul_d8f9af232935
