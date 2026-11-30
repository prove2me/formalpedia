-- Prove2me | Theorems.hex_05.hex_f5.Thm_LateralTheory_E_LeafShMapZeroPf_LeafShMapZero_of
-- name    : LateralTheory.E.LeafShMapZeroPf.LeafShMapZero_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:51:32.874356+00:00
-- url     : https://prove2.me/theorems/05f52466-40b7-5a6a-8563-b4bccc8ecfea
-- title:
--   Leaf Sh Map Zero Pf: Leaf Sh Map Zero of
-- statement:
--   The Leaf Sh Map Zero Pf construction uses the Leaf Sh Map Zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZeroSheafMaps.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZeroSheafMaps.lean#L42-L50

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_67.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafShMapZeroPf
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut

theorem LateralTheory.E.LeafShMapZeroPf.LeafShMapZero_of (hA : EtaleLift') (hB : LeafGen) : LeafShMapZero := by sorry
