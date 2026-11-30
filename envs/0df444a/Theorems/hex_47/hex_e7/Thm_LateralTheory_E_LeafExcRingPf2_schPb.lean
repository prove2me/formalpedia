-- Prove2me | Theorems.hex_47.hex_e7.Thm_LateralTheory_E_LeafExcRingPf2_schPb
-- name    : LateralTheory.E.LeafExcRingPf2.schPb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:05.009446+00:00
-- url     : https://prove2.me/theorems/47e7c15e-4de2-5906-83f8-9edd22a6f95a
-- title:
--   Leaf Exc Ring Pf2: sch Pb
-- statement:
--   The Leaf Exc Ring Pf2 construction uses the sch Pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingOf.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingOf.lean#L8-L11

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf2
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf

theorem LateralTheory.E.LeafExcRingPf2.schPb {X Y : Scheme.{0}} (g : Y ⟶ X) (U : X.Opens) :
    IsPullback (sch.map (g ∣_ U)) (sch.map (g ⁻¹ᵁ U).ι) (sch.map U.ι) (sch.map g) := by sorry
