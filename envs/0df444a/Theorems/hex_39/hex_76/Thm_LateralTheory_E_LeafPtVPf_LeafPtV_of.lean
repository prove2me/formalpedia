-- Prove2me | Theorems.hex_39.hex_76.Thm_LateralTheory_E_LeafPtVPf_LeafPtV_of
-- name    : LateralTheory.E.LeafPtVPf.LeafPtV_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:39:34.328465+00:00
-- url     : https://prove2.me/theorems/397609fe-51c8-59a0-a6ff-00d63a565c57
-- title:
--   Leaf Pt VPf: Leaf Pt V of
-- statement:
--   The Leaf Pt VPf construction uses the Leaf Pt V of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtVPf.lean#L68-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtVPf.lean#L68-L95

import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Definitions.hex_9d.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_LeafPtVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafPtVPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling
  LateralTheory.E.SecondDegreeKilling.Comp LateralTheory.E.SecondDegreeKilling.Nbhd

theorem LateralTheory.E.LeafPtVPf.LeafPtV_of : LateralTheory.E.SecondDegreeKilling.LeafPtV := by sorry
