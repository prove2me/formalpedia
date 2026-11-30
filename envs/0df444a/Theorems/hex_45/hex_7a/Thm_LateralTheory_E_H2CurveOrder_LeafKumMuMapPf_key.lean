-- Prove2me | Theorems.hex_45.hex_7a.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuMapPf_key
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.key
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:32:59.210293+00:00
-- url     : https://prove2.me/theorems/457a72d1-7503-4851-af05-b061e729c40b
-- title:
--   Leaf Kum Mu Map Pf: key
-- statement:
--   The Leaf Kum Mu Map Pf construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuMapPf.lean#L155-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuMapPf.lean#L155-L159

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
variable (q : ℕ) [NeZero q]

theorem LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.key : Functor.whiskerRight (toSheafify Scheme.etaleTopology.{0} (Scheme.Γ ⋙ twF q 1)) (rs q) ≫ (kappa q).hom =
    nuP q ≫ tG := by sorry
