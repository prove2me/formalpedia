-- Prove2me | Theorems.hex_2a.hex_61.Thm_LateralTheory_KummerTheory_TwRes0_of
-- name    : LateralTheory.KummerTheory.TwRes0_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:19.713139+00:00
-- url     : https://prove2.me/theorems/2a6142f5-8e63-5e1f-bd84-9f92db459b9a
-- title:
--   Kummer Theory: Tw Res0 of
-- statement:
--   The Kummer Theory construction uses the Tw Res0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimIsPrimitiveRoot.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimIsPrimitiveRoot.lean#L111-L114

import Definitions.hex_32.hex_f9.Def_Development_EtaleCohomology_KummerTheory_OneExPf
import Definitions.hex_b1.hex_45.Def_Development_EtaleCohomology_KummerTheory_PrimIsPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.TwRes0_of : TwRes0 := by sorry
