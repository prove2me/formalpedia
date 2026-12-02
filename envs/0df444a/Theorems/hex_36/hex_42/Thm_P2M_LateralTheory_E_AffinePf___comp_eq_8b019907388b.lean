-- Prove2me | Theorems.hex_36.hex_42.Thm_P2M_LateralTheory_E_AffinePf___comp_eq_8b019907388b
-- name    : P2M_LateralTheory_E_AffinePf___comp_eq_8b019907388b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:31.306708+00:00
-- url     : https://prove2.me/theorems/3642a765-7c6d-5f8c-8b20-4cd23aac92bc
-- title:
--   P2 M Lateral Theory E Affine Pf   comp eq 8b019907388b: P2 M Lateral Theory E Affine Pf   comp eq 8b019907388b
-- statement:
--   The P2 M Lateral Theory E Affine Pf   comp eq 8b019907388b construction uses the P2 M Lateral Theory E Affine Pf   comp eq 8b019907388b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AffinePf.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AffinePf.lean#L21-L28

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

theorem P2M_LateralTheory_E_AffinePf___comp_eq_8b019907388b {T : CommRingCat.{0}} {X : Scheme.{0}} (p : X ⟶ Spec T) (V : X.Opens) (hV : IsAffineOpen V) :
    V.ι ≫ p = hV.isoSpec.hom ≫ Spec.map (gam p V) := by sorry

alias «LateralTheory».«E».«AffinePf».«ι_comp_eq» := P2M_LateralTheory_E_AffinePf___comp_eq_8b019907388b
