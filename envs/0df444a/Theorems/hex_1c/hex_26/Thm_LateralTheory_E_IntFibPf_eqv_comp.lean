-- Prove2me | Theorems.hex_1c.hex_26.Thm_LateralTheory_E_IntFibPf_eqv_comp
-- name    : LateralTheory.E.IntFibPf.eqv_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:54:06.755242+00:00
-- url     : https://prove2.me/theorems/1c2629cf-a72a-5842-9778-57151628e3e3
-- title:
--   Int Fib Pf: eqv comp
-- statement:
--   The Int Fib Pf construction uses the eqv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntFibPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntFibPf.lean#L8-L13

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntPBPf
import Definitions.hex_50.hex_4b.Def_Development_EtaleCohomology_EtaleSheaves_IntFibPf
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
open LateralTheory LateralTheory.E LateralTheory.E.IntFibPf

theorem LateralTheory.E.IntFibPf.eqv_comp {R : Type} [CommRing R] {E E' E'' : Spc} (f : E ⟶ E') (g : E' ⟶ E'') (F : Shv R)
    (hf : Eqv R f F) (hg : Eqv R g F) : Eqv R (f ≫ g) F := by sorry
