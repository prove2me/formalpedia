-- Prove2me | Theorems.hex_06.hex_55.Thm_LateralTheory_E_RootPf_Root_of
-- name    : LateralTheory.E.RootPf.Root_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:59:00.567902+00:00
-- url     : https://prove2.me/theorems/06558183-5af8-58b3-b75e-1169c5e3535c
-- title:
--   Root Pf: Root of
-- statement:
--   The Root Pf construction uses the Root of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootPf.lean#L33-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootPf.lean#L33-L90

import Definitions.hex_71.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_ChartSurjCut
import Definitions.hex_5b.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_RootPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.RootPf

theorem LateralTheory.E.RootPf.Root_of : LateralTheory.E.ChartSurjCut.Root := by sorry
