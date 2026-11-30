-- Prove2me | Theorems.hex_0a.hex_05.Thm_LateralTheory_KummerTheory_shinv_eqv_right
-- name    : LateralTheory.KummerTheory.shinv_eqv_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:09.486114+00:00
-- url     : https://prove2.me/theorems/0a05571e-3fd4-5dba-a322-6b7d1fa495a4
-- title:
--   Kummer Theory: shinv eqv right
-- statement:
--   The Kummer Theory construction uses the shinv eqv right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInvPf.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInvPf.lean#L22-L25

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_e0.hex_e1.Def_Development_EtaleCohomology_KummerTheory_SHInvPf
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
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.shinv_eqv_right {R : Type} [CommRing R] {E E' E'' : Spc} {f : E ⟶ E'} {g : E' ⟶ E''} {F : Shv R}
    (hf : Eqv R f F) (hfg : Eqv R (f ≫ g) F) : Eqv R g F := by sorry
