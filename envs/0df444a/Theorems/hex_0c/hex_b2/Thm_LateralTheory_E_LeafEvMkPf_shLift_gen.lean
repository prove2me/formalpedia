-- Prove2me | Theorems.hex_0c.hex_b2.Thm_LateralTheory_E_LeafEvMkPf_shLift_gen
-- name    : LateralTheory.E.LeafEvMkPf.shLift_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:44.829946+00:00
-- url     : https://prove2.me/theorems/0cb242fc-94e5-539d-a91e-b39f73975315
-- title:
--   Leaf Ev Mk Pf: sh Lift gen
-- statement:
--   The Leaf Ev Mk Pf construction uses the sh Lift gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafEvMkPf.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafEvMkPf.lean#L39-L44

import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
import Definitions.hex_db.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LeafEvMkPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafEvMkPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafEvMkPf.shLift_gen {P : PSh} {F : Shv R} (a : ∀ U : Scheme.{0}, P.obj (op U) → Sec F U) (ha) (U : Scheme.{0})
    (x : P.obj (op U)) : ((shLift a ha).hom.app (op U)).hom (freeGen R P U x) = a U x := by sorry
