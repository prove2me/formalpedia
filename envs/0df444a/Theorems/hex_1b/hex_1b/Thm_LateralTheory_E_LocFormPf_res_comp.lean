-- Prove2me | Theorems.hex_1b.hex_1b.Thm_LateralTheory_E_LocFormPf_res_comp
-- name    : LateralTheory.E.LocFormPf.res_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:49:32.51606+00:00
-- url     : https://prove2.me/theorems/1b1bd753-c18b-5dae-a837-dc1a21dcb618
-- title:
--   Loc Form Pf: res comp
-- statement:
--   The Loc Form Pf construction uses the res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean#L30-L34

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf

theorem LateralTheory.E.LocFormPf.res_comp {R : Type} [CommRing R] (F : Shv R) {X W V : Scheme.{0}} (k : X ⟶ W) (h : W ⟶ V) (s : Sec F V) :
    Sec.res (k ≫ h) s = Sec.res k (Sec.res h s) := by sorry
