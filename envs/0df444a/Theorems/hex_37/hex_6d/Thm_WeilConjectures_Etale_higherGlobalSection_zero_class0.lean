-- Prove2me | Theorems.hex_37.hex_6d.Thm_WeilConjectures_Etale_higherGlobalSection_zero_class0
-- name    : WeilConjectures.Etale.higherGlobalSection_zero_class0
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:02.89041+00:00
-- url     : https://prove2.me/theorems/376df843-2867-5e25-88c9-fd1436663263
-- title:
--   Reading degree-zero global sections in $H^0(f_*R)$
-- statement:
--   For $f:P\to S$, $F$ with injective resolution $R$ and $x\in\mathrm{Ext}^0(\mathbb Z_P,F)$ given by $\varphi$, the degree-zero reading of the global section of $x$ is the class of $\varphi$ followed by the augmentation $F\to R^0$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_36.hex_38.Def_WeilConjectures_Etale_O4e8e0
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.higherGlobalSection_zero_class0 {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P}
    (R : InjectiveResolution F) (φ : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ F) :
    let eT := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let e := (freeSheafFunctor (smallEtaleSiteTopology P)).mapIso
      ((bcTopIsTerminal f).uniqueUpToIso (termIsTerminal P))
    let c := e.hom ≫ eT.hom ≫ φ ≫ R.ι.f 0
    let hc : c ≫ R.cocomplex.d 0 1 = 0 := by simp [c]
    (o4e8e0 f R).hom.hom.app (op (topEtale S))
      (higherGlobalSection f 0 (extPrecompIso eT F 0 (Ext.mk₀ φ))) =
    o4e8class0 (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R c hc := by sorry
