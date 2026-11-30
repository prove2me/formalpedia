-- Prove2me | Theorems.hex_37.hex_40.Thm_GroundTheory_Automorphic_LineKernel_khat_eq
-- name    : GroundTheory.Automorphic.LineKernel.khat_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:17:56.942798+00:00
-- url     : https://prove2.me/theorems/37401075-51b8-419f-b14e-39c0edeb5a3a
-- title:
--   Line Kernel: khat eq
-- statement:
--   The Line Kernel construction uses the khat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DixmierMalliavinLineKernel.lean#L266-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DixmierMalliavinLineKernel.lean#L266-L268

import Mathlib
import Definitions.hex_d2.hex_07.Def_GroundTheory_AutomorphicForms_DixmierMalliavinLineKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Real Function
open scoped ContDiff FourierTransform
noncomputable section
open GroundTheory.Automorphic.LineKernel

theorem GroundTheory.Automorphic.LineKernel.khat_eq (a r ξ : ℝ) :
    khat a r ξ = ∫ t, Complex.exp (↑(-2 * π * t * ξ) * Complex.I) * (kern a r t : ℂ) := by sorry
