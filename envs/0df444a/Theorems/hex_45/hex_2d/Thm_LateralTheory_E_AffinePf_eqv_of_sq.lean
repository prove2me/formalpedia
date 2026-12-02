-- Prove2me | Theorems.hex_45.hex_2d.Thm_LateralTheory_E_AffinePf_eqv_of_sq
-- name    : LateralTheory.E.AffinePf.eqv_of_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:09.983966+00:00
-- url     : https://prove2.me/theorems/452dc4c0-28fe-566d-8c0d-cbbc3f5307c9
-- title:
--   Affine Pf: eqv of sq
-- statement:
--   The Affine Pf construction uses the eqv of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AffinePf.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AffinePf.lean#L8-L19

import Definitions.hex_ec.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_GlobalPf
import Definitions.hex_de.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_AffinePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.GlobalPf
open LateralTheory LateralTheory.E LateralTheory.E.AffinePf

theorem LateralTheory.E.AffinePf.eqv_of_sq (R : Type) [CommRing R] (F : Shv R) {E₁ E₂ E₁' E₂' : Spc} (f : E₁ ⟶ E₂) (f' : E₁' ⟶ E₂')
    (a : E₁ ≅ E₁') (b : E₂ ≅ E₂') (h : f ≫ b.hom = a.hom ≫ f') (hf : Eqv R f' F) : Eqv R f F := by sorry
