-- Prove2me | Theorems.hex_27.hex_46.Thm_LateralTheory_E_LeafInj0WPf_LeafInj0W_of
-- name    : LateralTheory.E.LeafInj0WPf.LeafInj0W_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:26.824149+00:00
-- url     : https://prove2.me/theorems/27464113-5511-5208-b1d3-c0a3c7c1d52a
-- title:
--   Leaf Inj0 WPf: Leaf Inj0 W of
-- statement:
--   The Leaf Inj0 WPf construction uses the Leaf Inj0 W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleStandingHypothesesImplyRestrictionAxiom.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleStandingHypothesesImplyRestrictionAxiom.lean#L88-L97

import Definitions.hex_7c.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafInj0Of
import Definitions.hex_9a.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_EtaleStandingHypothesesImplyRestrictionAxiom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafInj0WPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf

theorem LateralTheory.E.LeafInj0WPf.LeafInj0W_of (hT : LeafSecTw) : LeafInj0W := by sorry
