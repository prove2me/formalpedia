-- Prove2me | Theorems.hex_3d.hex_65.Thm_LateralTheory_E_LeafNewtonPf_uniq
-- name    : LateralTheory.E.LeafNewtonPf.uniq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:39.34271+00:00
-- url     : https://prove2.me/theorems/3d65a376-782a-5905-afb1-07f5b190ee6d
-- title:
--   Leaf Newton Pf: uniq
-- statement:
--   The Leaf Newton Pf construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean#L11-L13

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_9d.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafNewtonPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open LateralTheory LateralTheory.E LateralTheory.E.LeafNewtonPf

theorem LateralTheory.E.LeafNewtonPf.uniq {A : Type 1} [CommRing A] {f g s : PowerSeries A} (hf : constantCoeff f = 1) (h : s * f = g) :
    g * f.invOfUnit 1 = s := by sorry
