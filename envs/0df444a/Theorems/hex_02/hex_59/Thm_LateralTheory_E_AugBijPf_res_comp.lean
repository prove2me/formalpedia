-- Prove2me | Theorems.hex_02.hex_59.Thm_LateralTheory_E_AugBijPf_res_comp
-- name    : LateralTheory.E.AugBijPf.res_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:39.001284+00:00
-- url     : https://prove2.me/theorems/0259f263-9003-5f2d-94c9-b949c3a20e77
-- title:
--   Aug Bij Pf: res comp
-- statement:
--   The Aug Bij Pf construction uses the res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L34-L36

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf

theorem LateralTheory.E.AugBijPf.res_comp {R : Type} [CommRing R] {F : Shv R} {W V U : Scheme.{0}} (f : W ⟶ V) (g : V ⟶ U) (x : Sec F U) :
    Sec.res f (Sec.res g x) = Sec.res (f ≫ g) x := by sorry
