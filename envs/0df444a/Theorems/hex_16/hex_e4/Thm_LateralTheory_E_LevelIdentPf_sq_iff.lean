-- Prove2me | Theorems.hex_16.hex_e4.Thm_LateralTheory_E_LevelIdentPf_sq_iff
-- name    : LateralTheory.E.LevelIdentPf.sq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:00.44334+00:00
-- url     : https://prove2.me/theorems/16e41cc4-e66e-5622-83ea-ff7491e3af60
-- title:
--   Level Ident Pf: sq iff
-- statement:
--   The Level Ident Pf construction uses the sq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LevelIdentPf.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LevelIdentPf.lean#L41-L57

import Definitions.hex_a7.hex_fb.Def_Development_EtaleCohomology_EtaleSheaves_DescentInduction
import Definitions.hex_df.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LevelIdentPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LevelIdentPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LevelIdentPf.sq_iff {A B C D : Type*} {a : B → D} {b : A → B} {c : C → D} {d : A → C}
    (w : ∀ x, a (b x) = c (d x)) (ha : Function.Bijective a) (hd : Function.Bijective d) :
    (Function.Bijective b ↔ Function.Bijective c) ∧ (Function.Injective b ↔ Function.Injective c) := by sorry
