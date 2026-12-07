-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PowerIntegral_integrand_split_c8867dc4ca34
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:20.450573+00:00
-- url     : https://prove2.me/submissions/390777e7-df54-4474-8770-7d1df696e966

import Mathlib
import Definitions.hex_20.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
import Definitions.hex_ec.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPowerIntegral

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
open MeasureTheory Set Real
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace PowerIntegral
theorem _root_.solution (a s u t : ℝ) :
    u ^ (s - 1) * exp (-((t ^ 2 + a ^ 2) * u)) =
      (u ^ (s - 1) * exp (-(a ^ 2 * u))) * exp (-u * t ^ 2) := by
  rw [mul_assoc, ← exp_add]
  ring_nf
end PowerIntegral
end GroundTheory.Heights₂.Heights.ChowlaSelberg
