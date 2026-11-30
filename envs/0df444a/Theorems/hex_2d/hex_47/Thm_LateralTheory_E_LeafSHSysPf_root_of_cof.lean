-- Prove2me | Theorems.hex_2d.hex_47.Thm_LateralTheory_E_LeafSHSysPf_root_of_cof
-- name    : LateralTheory.E.LeafSHSysPf.root_of_cof
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:33:35.279137+00:00
-- url     : https://prove2.me/theorems/2d471e9c-8666-4102-9827-bce89940ff88
-- title:
--   Leaf SHSys Pf: root of cof
-- statement:
--   The Leaf SHSys Pf construction uses the root of cof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSysPf.lean#L70-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSysPf.lean#L70-L95

import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHSysPf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBStalkPf
open Polynomial

theorem LateralTheory.E.LeafSHSysPf.root_of_cof {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D)
    {Ω : Type} [Field Ω] (ω : c.pt →+* Ω)
    (H : ∀ (j : J) (E : Type) (_ : CommRing E) (_ : Algebra (D.obj j) E) (_ : Algebra.Etale (D.obj j) E) (ψ : E →+* Ω),
      ψ.comp (algebraMap (D.obj j) E) = ω.comp (c.ι.app j).hom →
      ∃ (j' : J) (g : j ⟶ j') (φ : E →+* D.obj j'), φ.comp (algebraMap (D.obj j) E) = (D.map g).hom ∧
        ω.comp ((c.ι.app j').hom.comp φ) = ψ)
    (j : J) (P : (D.obj j)[X]) (hP : P.Monic) (y : Ω) (hy : (P.map (ω.comp (c.ι.app j).hom)).eval y = 0)
    (hd : (P.derivative.map (ω.comp (c.ι.app j).hom)).eval y ≠ 0) :
    ∃ b : c.pt, (P.map (c.ι.app j).hom).eval b = 0 ∧ ω b = y := by sorry
