-- Prove2me | Theorems.hex_3e.hex_9b.Thm_LateralTheory_E_ContAffPf_isoSpec_inv_nat
-- name    : LateralTheory.E.ContAffPf.isoSpec_inv_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:15.741254+00:00
-- url     : https://prove2.me/theorems/3e9b96c6-9aa8-50f1-995e-f3919f146dcd
-- title:
--   Cont Aff Pf: iso Spec inv nat
-- statement:
--   The Cont Aff Pf construction uses the iso Spec inv nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContAffPf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContAffPf.lean#L8-L10

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_77.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_ContAffPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf
open LateralTheory LateralTheory.E LateralTheory.E.ContAffPf

theorem LateralTheory.E.ContAffPf.isoSpec_inv_nat {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y) :
    Spec.map f.appTop ≫ Y.isoSpec.inv = X.isoSpec.inv ≫ f := by sorry
