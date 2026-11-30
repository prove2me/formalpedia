-- Prove2me | Theorems.hex_33.hex_c8.Thm_LateralTheory_E_ContAffPf_pp
-- name    : LateralTheory.E.ContAffPf.pp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:19.689976+00:00
-- url     : https://prove2.me/theorems/33c8b1d9-a3c3-5d74-81d4-c4125addc4fb
-- title:
--   Cont Aff Pf: pp
-- statement:
--   The Cont Aff Pf construction uses the pp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContAffPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContAffPf.lean#L12-L14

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

theorem LateralTheory.E.ContAffPf.pp {R : Type} [CommRing R] {A B C E : Spc} (a : A ⟶ B) (b : B ⟶ E) (c : A ⟶ C) (d : C ⟶ E) (h : a ≫ b = c ≫ d)
    (F : Shv R) (n : ℤ) (x : H R E F n) : pull R a F n (pull R b F n x) = pull R c F n (pull R d F n x) := by sorry
