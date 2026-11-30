-- Prove2me | Theorems.hex_3f.hex_38.Thm_LateralTheory_KummerTheory_InjSlice_of
-- name    : LateralTheory.KummerTheory.InjSlice_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:49.989335+00:00
-- url     : https://prove2.me/theorems/3f38a15e-3e8b-459d-9390-9e43f60aeb73
-- title:
--   Kummer Theory: Inj Slice of
-- statement:
--   The Kummer Theory construction uses the Inj Slice of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/InjSlicePf.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/InjSlicePf.lean#L22-L28

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_85.hex_55.Def_Development_EtaleCohomology_KummerTheory_InjSlicePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.InjSlice_of (hF : ForgetInj) : InjSlice := by sorry
