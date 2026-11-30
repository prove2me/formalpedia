-- Prove2me | Theorems.hex_05.hex_78.Thm_LateralTheory_E_FibClosedPf_FibClosed_of
-- name    : LateralTheory.E.FibClosedPf.FibClosed_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:34.29303+00:00
-- url     : https://prove2.me/theorems/0578d56e-3950-5453-84c5-a7c1dd8a099e
-- title:
--   Fib Closed Pf: Fib Closed of
-- statement:
--   The Fib Closed Pf construction uses the Fib Closed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibClosedPf.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibClosedPf.lean#L23-L28

import Definitions.hex_5e.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_FibClosed
import Definitions.hex_55.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibClosedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.FibPf
open LateralTheory LateralTheory.E LateralTheory.E.FibClosedPf

theorem LateralTheory.E.FibClosedPf.FibClosed_of (hZ : ZLG) (h0 : HZero) (hA : AICAcyc) (hQ : FibQCQS) (hS : FibStalk) : FibClosed := by sorry
