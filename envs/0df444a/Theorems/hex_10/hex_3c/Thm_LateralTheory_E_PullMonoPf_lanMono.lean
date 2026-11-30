-- Prove2me | Theorems.hex_10.hex_3c.Thm_LateralTheory_E_PullMonoPf_lanMono
-- name    : LateralTheory.E.PullMonoPf.lanMono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:51:30.47619+00:00
-- url     : https://prove2.me/theorems/103c8a6e-c999-503f-a0d1-3bafd7b712aa
-- title:
--   Pull Mono Pf: lan Mono
-- statement:
--   The Pull Mono Pf construction uses the lan Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PullMonoPf.lean#L76-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PullMonoPf.lean#L76-L110

import Definitions.hex_d6.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf
import Definitions.hex_f7.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_PullMonoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.PullMonoPf
universe u
variable {X : Scheme.{0}} (V : Scheme.{0})

theorem LateralTheory.E.PullMonoPf.lanMono (R : Type) [CommRing R] (X : Scheme.{0}) :
    ((Over.forget X).op.lan : ((Over X)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) ⥤ _).PreservesMonomorphisms := by sorry
