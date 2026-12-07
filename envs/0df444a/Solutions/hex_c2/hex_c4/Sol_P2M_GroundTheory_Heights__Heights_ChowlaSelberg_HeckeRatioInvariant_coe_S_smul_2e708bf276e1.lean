-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_coe_S_smul_2e708bf276e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:32:36.889134+00:00
-- url     : https://prove2.me/submissions/2077fbde-91cf-4650-b578-7fc6e7e1f785

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm
open scoped MatrixGroups
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
theorem _root_.solution (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := by
  rw [modular_S_smul, coe_mk]
end GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
