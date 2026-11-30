-- Prove2me | Theorems.hex_27.hex_29.Thm_LateralTheory_E_E4_isIntegral_adjoin_of
-- name    : LateralTheory.E.E4.isIntegral_adjoin_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:02.332947+00:00
-- url     : https://prove2.me/theorems/272968ee-f8b2-58f8-a0d4-530dac3af565
-- title:
--   E4: is Integral adjoin of
-- statement:
--   The E4 construction uses the is Integral adjoin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfF.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfF.lean#L38-L45

import Definitions.hex_31.hex_56.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfE
import Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial

theorem LateralTheory.E.E4.isIntegral_adjoin_of {k L : Type} [Field k] [Field L] [Algebra k L] (s : L) (x : L)
    (hx : IsIntegral (Algebra.adjoin k {s}) x) : IsIntegral (IntermediateField.adjoin k {s}) x := by sorry
