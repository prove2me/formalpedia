-- Prove2me | Theorems.hex_08.hex_ec.Thm_LateralTheory_E_CechSigmaProof_eqv_of_arrowIso
-- name    : LateralTheory.E.CechSigmaProof.eqv_of_arrowIso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:39.642475+00:00
-- url     : https://prove2.me/theorems/08ec73e5-23e9-5e3a-9374-e99948e868de
-- title:
--   Cech Sigma Proof: eqv of arrow Iso
-- statement:
--   The Cech Sigma Proof construction uses the eqv of arrow Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvOfCompRight.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvOfCompRight.lean#L49-L57

import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
import Definitions.hex_7a.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_EqvOfCompRight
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
open LateralTheory LateralTheory.E LateralTheory.E.CechSigmaProof
variable {R : Type} [CommRing R] {F : Shv R}

theorem LateralTheory.E.CechSigmaProof.eqv_of_arrowIso {E E' E₁ E₁' : Spc} {f : E ⟶ E'} {f' : E₁ ⟶ E₁'} (e : Arrow.mk f ≅ Arrow.mk f')
    (h : Eqv R f' F) : Eqv R f F := by sorry
