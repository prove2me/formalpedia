-- Prove2me | Theorems.hex_1b.hex_6c.Thm_LateralTheory_E_H2CurveOrder_GmSepPf_lineMap_nat
-- name    : LateralTheory.E.H2CurveOrder.GmSepPf.lineMap_nat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:08.508637+00:00
-- url     : https://prove2.me/theorems/1b6c34cf-214f-5c1d-a826-16d47a1e0c53
-- title:
--   Gm Sep Pf: line Map nat
-- statement:
--   The Gm Sep Pf construction uses the line Map nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/GmSepPf.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/GmSepPf.lean#L25-L31

import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.GmSepPf

theorem LateralTheory.E.H2CurveOrder.GmSepPf.lineMap_nat {W V : Scheme.{0}} (g : W ⟶ V) (a : Γ(V, ⊤)) :
    g ≫ lineMap V a = lineMap W (g.appTop a) := by sorry
