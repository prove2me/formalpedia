-- Prove2me | Theorems.hex_2f.hex_d0.Thm_LateralTheory_E_LeafExcRingPf_LeafExcRing_of
-- name    : LateralTheory.E.LeafExcRingPf.LeafExcRing_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:00.670617+00:00
-- url     : https://prove2.me/theorems/2fd0e780-9a84-50bf-a3ab-1d2008e6d3e8
-- title:
--   Leaf Exc Ring Pf: Leaf Exc Ring of
-- statement:
--   The Leaf Exc Ring Pf construction uses the Leaf Exc Ring of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingPf.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingPf.lean#L46-L53

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf
open LateralTheory.E.t_E6Cut

theorem LateralTheory.E.LeafExcRingPf.LeafExcRing_of (hE : LeafExc) (hC1 : LeafCov1) (hC2 : LeafCov2) (hP : LeafPb) : LeafExcRing := by sorry
