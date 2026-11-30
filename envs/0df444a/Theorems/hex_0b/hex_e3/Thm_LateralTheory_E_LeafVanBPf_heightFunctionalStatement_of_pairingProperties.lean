-- Prove2me | Theorems.hex_0b.hex_e3.Thm_LateralTheory_E_LeafVanBPf_heightFunctionalStatement_of_pairingProperties
-- name    : LateralTheory.E.LeafVanBPf.heightFunctionalStatement_of_pairingProperties
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:51:47.816017+00:00
-- url     : https://prove2.me/theorems/0be3a158-a781-503f-a23c-72afb1ba0601
-- title:
--   Leaf Van BPf: height Functional Statement of pairing Properties
-- statement:
--   The Leaf Van BPf construction uses the height Functional Statement of pairing Properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanBPf.lean#L82-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanBPf.lean#L82-L82

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanBPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut

theorem LateralTheory.E.LeafVanBPf.heightFunctionalStatement_of_pairingProperties (hy : Hyps) : B2 := by sorry
