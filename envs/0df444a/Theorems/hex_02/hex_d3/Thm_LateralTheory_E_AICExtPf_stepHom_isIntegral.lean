-- Prove2me | Theorems.hex_02.hex_d3.Thm_LateralTheory_E_AICExtPf_stepHom_isIntegral
-- name    : LateralTheory.E.AICExtPf.stepHom_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:52:57.847436+00:00
-- url     : https://prove2.me/theorems/02d3dfd1-fdb1-513e-8e5e-f77a8cfadd0d
-- title:
--   AICExt Pf: step Hom is Integral
-- statement:
--   The AICExt Pf construction uses the step Hom is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L89-L100

import Mathlib
import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf
universe u
variable (R : Type u) [CommRing R]

theorem LateralTheory.E.AICExtPf.stepHom_isIntegral : (stepHom R).IsIntegral := by sorry
