-- Prove2me | Theorems.hex_1b.hex_a7.Thm_LateralTheory_E_RootPowPf_RootPow_of
-- name    : LateralTheory.E.RootPowPf.RootPow_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:29.97075+00:00
-- url     : https://prove2.me/theorems/1ba705ac-c70d-5ab1-866f-b2be0e59520d
-- title:
--   Root Pow Pf: Root Pow of
-- statement:
--   The Root Pow Pf construction uses the Root Pow of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootPowPf.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootPowPf.lean#L87-L98

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_eb.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_RootPowPf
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
open LateralTheory LateralTheory.E LateralTheory.E.RootPowPf

theorem LateralTheory.E.RootPowPf.RootPow_of : LateralTheory.E.MulPf.RootPow := by sorry
