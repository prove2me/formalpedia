-- Prove2me | Theorems.hex_3a.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_cxHessian_const_mul_3f8b6c679e4e
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_cxHessian_const_mul_3f8b6c679e4e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:37.630216+00:00
-- url     : https://prove2.me/theorems/3ab4d987-b9ff-523e-b8ff-c56440a514d1
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope cx Hessian const mul 3f8b6c679e4e: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope cx Hessian const mul 3f8b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope cx Hessian const mul 3f8b6c679e4e construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope cx Hessian const mul 3f8b6c679e4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L39-L46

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_cxHessian_const_mul_3f8b6c679e4e {D : ℕ} (c : ℝ) (f : (Fin D → ℂ) → ℝ) (z : Fin D → ℂ) :
    cxHessian (fun y => c * f y) z = (c : ℂ) • cxHessian f z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«cxHessian_const_mul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_cxHessian_const_mul_3f8b6c679e4e
