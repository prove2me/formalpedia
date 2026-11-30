-- Prove2me | Theorems.hex_47.hex_d2.Thm_LateralTheory_E_LeafEvMkPf_comp_key
-- name    : LateralTheory.E.LeafEvMkPf.comp_key
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:44.801426+00:00
-- url     : https://prove2.me/theorems/47d25e18-5a0a-5d10-aea9-1820f9cdb05f
-- title:
--   Leaf Ev Mk Pf: comp key
-- statement:
--   The Leaf Ev Mk Pf construction uses the comp key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafEvMkPf.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafEvMkPf.lean#L53-L60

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
variable {E : Spc} {I : Cx R} {n : ℤ}

theorem LateralTheory.E.LeafEvMkPf.comp_key (a : ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + n = s → ∀ U : Scheme.{0}, Sx E p U → Sec (I.X s) U)
    (ha : ∀ p s h (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), Sec.res g (a p s h U x) = a p s h V (x.res g))
    (p q : ℕ) (hq : q = p) (s : ℤ) (h : -(p : ℤ) + n = s) (h' : -(q : ℤ) + n = s)
    (e : ((chains R).obj E).X (-(p : ℤ)) = ((chains R).obj E).X (-(q : ℤ))) :
    (chainsXIso R E p).inv ≫ eqToHom e ≫ comp a ha q s h' =
      shLift (P := E.obj (op (SimplexCategory.mk p))) (a p s h) (fun V U g x => ha p s h V U g x) := by sorry
