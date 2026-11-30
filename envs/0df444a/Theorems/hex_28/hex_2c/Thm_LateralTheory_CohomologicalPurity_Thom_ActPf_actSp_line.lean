-- Prove2me | Theorems.hex_28.hex_2c.Thm_LateralTheory_CohomologicalPurity_Thom_ActPf_actSp_line
-- name    : LateralTheory.CohomologicalPurity.Thom.ActPf.actSp_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:44.19888+00:00
-- url     : https://prove2.me/theorems/282cfeac-d52f-5187-808a-85cf8f8659fb
-- title:
--   Act Pf: act Sp line
-- statement:
--   The Act Pf construction uses the act Sp line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafActPf.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafActPf.lean#L122-L125

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_a5.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.ActPf
variable {d : ℕ} {A : Type} [CommRing A]

theorem LateralTheory.CohomologicalPurity.Thom.ActPf.actSp_line (M : Matrix (Fin d) (Fin d) A) (hM : IsUnit M.det) {k : ℕ} (hk : k ≤ 1) {E : Spc}
    (a : E ⟶ Pj (d + 1) k) (b : E ⟶ sp A) :
    actSp M hM hk a b ≫ Pj.line (d + 1) k = a ≫ Pj.line (d + 1) k := by sorry
