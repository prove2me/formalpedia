-- Prove2me | Theorems.hex_32.hex_00.Thm_LateralTheory_E_LeafExtTensPf_LeafExtTens_of
-- name    : LateralTheory.E.LeafExtTensPf.LeafExtTens_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:55:03.086649+00:00
-- url     : https://prove2.me/theorems/3200784a-8697-5f9e-862e-0e70c526bde4
-- title:
--   Leaf Ext Tens Pf: Leaf Ext Tens of
-- statement:
--   The Leaf Ext Tens Pf construction uses the Leaf Ext Tens of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExtTensPf.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExtTensPf.lean#L74-L77

import Definitions.hex_1d.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_PairExtensionOfTensorUniversal
import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafExtTensPf

theorem LateralTheory.E.LeafExtTensPf.LeafExtTens_of (hmono : LeafTensMono) (hqiso : LeafTensQIso) : LateralTheory.E.LeafPairExtPf2.LeafExtTens := by sorry
