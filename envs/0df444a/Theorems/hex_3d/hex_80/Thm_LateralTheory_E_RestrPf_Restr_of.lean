-- Prove2me | Theorems.hex_3d.hex_80.Thm_LateralTheory_E_RestrPf_Restr_of
-- name    : LateralTheory.E.RestrPf.Restr_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:01:09.777986+00:00
-- url     : https://prove2.me/theorems/3d8099e8-0158-5cc4-bec0-e00a94d8b661
-- title:
--   Restr Pf: Restr of
-- statement:
--   The Restr Pf construction uses the Restr of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RestrPf.lean#L13-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RestrPf.lean#L13-L53

import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Definitions.hex_f7.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_RestrPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
open LateralTheory LateralTheory.E LateralTheory.E.RestrPf

theorem LateralTheory.E.RestrPf.Restr_of : Restr := by sorry
