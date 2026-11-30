-- Prove2me | Theorems.hex_20.hex_1e.Thm_LateralTheory_E_LeafInj0VPf_LeafInj0V_of_sec
-- name    : LateralTheory.E.LeafInj0VPf.LeafInj0V_of_sec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:56:42.76921+00:00
-- url     : https://prove2.me/theorems/201e5a94-f107-53c9-a8d2-2ff044124946
-- title:
--   Leaf Inj0 VPf: Leaf Inj0 V of sec
-- statement:
--   The Leaf Inj0 VPf construction uses the Leaf Inj0 V of sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelativeCohomologyForgetInjectiveDegreeZeroOfSub.lean#L125-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelativeCohomologyForgetInjectiveDegreeZeroOfSub.lean#L125-L133

import Definitions.hex_7c.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafInj0Of
import Definitions.hex_ec.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_RelativeCohomologyForgetInjectiveDegreeZeroOfSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafInj0VPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf

theorem LateralTheory.E.LeafInj0VPf.LeafInj0V_of_sec (hT : LeafSecTr) (hS : LeafSecV) : LeafInj0V := by sorry
