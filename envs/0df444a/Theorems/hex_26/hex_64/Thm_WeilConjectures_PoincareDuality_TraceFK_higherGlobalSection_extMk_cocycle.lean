-- Prove2me | Theorems.hex_26.hex_64.Thm_WeilConjectures_PoincareDuality_TraceFK_higherGlobalSection_extMk_cocycle
-- name    : WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_extMk_cocycle
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:17.942061+00:00
-- url     : https://prove2.me/theorems/2664f6c1-8147-5049-9b85-fc6c57c134a2
-- title:
--   Global classes in higher direct images on cocycles
-- statement:
--   The global section of $R^{n+1}f_*F$ given by the class of a cocycle of an injective resolution is the class of the cocycle in the pushed-forward resolution.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

theorem WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_extMk_cocycle
    {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P}
    (R : InjectiveResolution F) (n : ℕ)
    (c : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ R.cocomplex.X (n + 1))
    (hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    let eT := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let e := (freeSheafFunctor (smallEtaleSiteTopology P)).mapIso
      ((bcTopIsTerminal f).uniqueUpToIso (termIsTerminal P))
    let c' := e.hom ≫ eT.hom ≫ c
    let hc' : c' ≫ R.cocomplex.d (n + 1) (n + 2) = 0 := by
      simp only [c', Category.assoc, hc, comp_zero]
    (higherDirectImageIsoHomology f R n).hom.hom.app (op (topEtale S))
      (higherGlobalSection f (n + 1)
        (extPrecompIso eT F (n + 1) (R.extMk c (n + 2) rfl hc))) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R n c' hc' := by sorry
