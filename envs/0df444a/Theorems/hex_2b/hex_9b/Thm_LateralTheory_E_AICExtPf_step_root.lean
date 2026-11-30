-- Prove2me | Theorems.hex_2b.hex_9b.Thm_LateralTheory_E_AICExtPf_step_root
-- name    : LateralTheory.E.AICExtPf.step_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:57:33.194222+00:00
-- url     : https://prove2.me/theorems/2b9b32a2-3884-442e-aa77-6ce0986b671b
-- title:
--   AICExt Pf: step root
-- statement:
--   The AICExt Pf construction uses the step root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L27-L30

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

theorem LateralTheory.E.AICExtPf.step_root (p : MonP R) :
    (p.1.map (stepHom R)).eval (Ideal.Quotient.mk (stepIdeal R) (MvPolynomial.X p)) = 0 := by sorry
