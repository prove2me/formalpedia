-- Prove2me | Theorems.hex_15.hex_9e.Thm_LateralTheory_E_SysFMPfSys_basicOpen_one_sub
-- name    : LateralTheory.E.SysFMPfSys.basicOpen_one_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:24:21.659701+00:00
-- url     : https://prove2.me/theorems/159ee1b9-d1c1-558d-97bc-f5d1dcca373b
-- title:
--   Sys FMPf Sys: basic Open one sub
-- statement:
--   The Sys FMPf Sys construction uses the basic Open one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfSys.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfSys.lean#L11-L21

import Definitions.hex_0e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfAlg
import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.SysFMPfAlg
open LateralTheory LateralTheory.E LateralTheory.E.SysFMPfSys

theorem LateralTheory.E.SysFMPfSys.basicOpen_one_sub {X : Scheme.{0}} {s : Γ(X, ⊤)} (hs : IsIdempotentElem s) (x : X) :
    x ∉ X.basicOpen s ↔ x ∈ X.basicOpen (1 - s) := by sorry
