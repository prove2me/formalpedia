-- Prove2me | Theorems.hex_43.hex_95.Thm_LateralTheory_E_NeighbourhoodSystemGluing_LeafNSysGlue_of
-- name    : LateralTheory.E.NeighbourhoodSystemGluing.LeafNSysGlue_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:54:50.281692+00:00
-- url     : https://prove2.me/theorems/4395894e-c777-56f5-b9f7-70f33376d419
-- title:
--   Neighbourhood System Gluing: Leaf NSys Glue of
-- statement:
--   The Neighbourhood System Gluing construction uses the Leaf NSys Glue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNSysGlueOf.lean#L16-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNSysGlueOf.lean#L16-L59

import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Definitions.hex_68.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafNSysGlueOf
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
open LateralTheory LateralTheory.E LateralTheory.E.NeighbourhoodSystemGluing
open LateralTheory.E.LeafSHSysPf

theorem LateralTheory.E.NeighbourhoodSystemGluing.LeafNSysGlue_of (hR : LeafRingSys) : LeafNSysGlue := by sorry
