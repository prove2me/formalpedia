-- Prove2me | Theorems.hex_41.hex_a6.Thm_LateralTheory_E_LocSlicePf_InjOver_of
-- name    : LateralTheory.E.LocSlicePf.InjOver_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:07.488139+00:00
-- url     : https://prove2.me/theorems/41a66f63-e35b-56a4-af09-6ca66d6c3fc6
-- title:
--   Loc Slice Pf: Inj Over of
-- statement:
--   The Loc Slice Pf construction uses the Inj Over of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalSlices/LocSliceOf.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalSlices/LocSliceOf.lean#L12-L17

import Definitions.hex_2a.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices
import Definitions.hex_d6.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 HomologicalComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSlicePf

theorem LateralTheory.E.LocSlicePf.InjOver_of (hM : PullMono) : InjOver := by sorry
