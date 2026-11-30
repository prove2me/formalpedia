-- Prove2me | Theorems.hex_34.hex_9a.Thm_LateralTheory_E_LeafVanBStalkPf_rB_comp
-- name    : LateralTheory.E.LeafVanBStalkPf.rB_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:37.531002+00:00
-- url     : https://prove2.me/theorems/349a12e8-2edc-5ed4-a234-f6d4a08d6c7f
-- title:
--   Leaf Van BStalk Pf: r B comp
-- statement:
--   The Leaf Van BStalk Pf construction uses the r B comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanBStalkPf.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanBStalkPf.lean#L36-L50

import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanBStalkPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafVanBPf

theorem LateralTheory.E.LeafVanBStalkPf.rB_comp (q : ℕ) (i : ℤ) {B W : Scheme.{0}} (ι : W ⟶ B) {U U' U'' : B.Etale} (a : U' ⟶ U) (b : U'' ⟶ U')
    (m : ℤ) (c : Hrel (ZMod q) (sch.map (prB ι U)) (tw q i) m) :
    rB q i ι (b ≫ a) m c = rB q i ι b m (rB q i ι a m c) := by sorry
