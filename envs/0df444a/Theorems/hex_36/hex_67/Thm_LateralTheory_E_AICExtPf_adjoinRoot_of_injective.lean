-- Prove2me | Theorems.hex_36.hex_67.Thm_LateralTheory_E_AICExtPf_adjoinRoot_of_injective
-- name    : LateralTheory.E.AICExtPf.adjoinRoot_of_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:19:11.957932+00:00
-- url     : https://prove2.me/theorems/3667ddb9-6325-455a-a38b-2d6c5b55ef88
-- title:
--   AICExt Pf: adjoin Root of injective
-- statement:
--   The AICExt Pf construction uses the adjoin Root of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L32-L39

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

theorem LateralTheory.E.AICExtPf.adjoinRoot_of_injective {T : Type u} [CommRing T] (q : T[X]) (hq : q.Monic)
    (hd : 0 < q.natDegree) : Function.Injective (AdjoinRoot.of q) := by sorry
