-- Prove2me | Theorems.hex_2a.hex_c8.Thm_LateralTheory_E_LeafTwSecPf_LeafTwLB_of
-- name    : LateralTheory.E.LeafTwSecPf.LeafTwLB_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:22.654698+00:00
-- url     : https://prove2.me/theorems/2ac82132-b578-5e0e-91be-e7399c5b4aad
-- title:
--   Leaf Tw Sec Pf: Leaf Tw LB of
-- statement:
--   The Leaf Tw Sec Pf construction uses the Leaf Tw LB of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwSecPf.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwSecPf.lean#L67-L71

import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwSecPf

theorem LateralTheory.E.LeafTwSecPf.LeafTwLB_of (hI : LeafTwInj) (hS : LeafTwSurj) : LeafTwLB := by sorry
