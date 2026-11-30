-- Prove2me | Theorems.hex_23.hex_d0.Thm_LateralTheory_E_AICExtPf_finite_roots
-- name    : LateralTheory.E.AICExtPf.finite_roots
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:19:10.036894+00:00
-- url     : https://prove2.me/theorems/23d0143e-0c8c-40c4-a3dc-b53bea4b05a9
-- title:
--   AICExt Pf: finite roots
-- statement:
--   The AICExt Pf construction uses the finite roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L41-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L41-L62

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

theorem LateralTheory.E.AICExtPf.finite_roots (F : Finset (MonP R)) : ∃ (T : Type u) (_ : CommRing T) (φ : R →+* T),
    Function.Injective φ ∧ ∀ p ∈ F, ∃ a : T, (p.1.map φ).eval a = 0 := by sorry
