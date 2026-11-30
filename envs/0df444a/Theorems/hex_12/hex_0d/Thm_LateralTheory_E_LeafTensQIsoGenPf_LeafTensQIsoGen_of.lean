-- Prove2me | Theorems.hex_12.hex_0d.Thm_LateralTheory_E_LeafTensQIsoGenPf_LeafTensQIsoGen_of
-- name    : LateralTheory.E.LeafTensQIsoGenPf.LeafTensQIsoGen_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:40:11.760325+00:00
-- url     : https://prove2.me/theorems/120df51a-84b8-4b07-93fd-53ae413b2cfe
-- title:
--   Leaf Tens QIso Gen Pf: Leaf Tens QIso Gen of
-- statement:
--   The Leaf Tens QIso Gen Pf construction uses the Leaf Tens QIso Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensQIsoGenPf.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensQIsoGenPf.lean#L24-L27

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_78.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleComplexAcyclicIffLocalExactness
import Definitions.hex_45.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoGenPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensQIsoGenPf

theorem LateralTheory.E.LeafTensQIsoGenPf.LeafTensQIsoGen_of : LateralTheory.E.LeafTensQIsoPf.LeafTensQIsoGen := by sorry
