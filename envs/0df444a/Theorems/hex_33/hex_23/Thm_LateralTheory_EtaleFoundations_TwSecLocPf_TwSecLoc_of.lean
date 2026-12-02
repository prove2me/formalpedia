-- Prove2me | Theorems.hex_33.hex_23.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_TwSecLoc_of
-- name    : LateralTheory.EtaleFoundations.TwSecLocPf.TwSecLoc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:40:37.844784+00:00
-- url     : https://prove2.me/theorems/33231415-a22d-5324-b56a-c5839766ad0a
-- title:
--   Tw Sec Loc Pf: Tw Sec Loc of
-- statement:
--   The Tw Sec Loc Pf construction uses the Tw Sec Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwSecLocPfR.lean#L93-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwSecLocPfR.lean#L93-L108

import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Definitions.hex_11.hex_2f.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwSecLocPf

theorem LateralTheory.EtaleFoundations.TwSecLocPf.TwSecLoc_of (hZ : ZarPow) : LateralTheory.EtaleFoundations.TwLocPf.TwSecLoc := by sorry
