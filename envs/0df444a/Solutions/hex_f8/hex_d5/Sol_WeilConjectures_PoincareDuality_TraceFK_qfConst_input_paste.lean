-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfConst_input_paste
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:59:46.036752+00:00
-- url     : https://prove2.me/submissions/d225b096-4a8f-4db6-a38a-610afb7a6cc3

import Mathlib
import Theorems.hex_83.hex_42.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_mapped_coefficient_square
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfConst_input_paste`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem qfConst_transport_input {U P Y P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) {p' : P' ⟶ Y'} [IsOpenImmersion j]
    {i : P' ⟶ P} {v : Y' ⟶ Y} (hP : IsPullback i p' p v) (A : Ab.{1}) :
    let D := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const Y A))
    let C := (shriek j).obj (const U A)
    let a : C ⟶ D := (shriek j).map (constIso (j ≫ p) A).inv
    let B := higherDirectImageBaseChangeNat hP 0
    let L := higherDirectImage p 0 ⋙ smallEtalePullback v
    let R := smallEtalePullback i ⋙ higherDirectImage p' 0
    ∀ {X : SmallEtaleAbelianSheaf Y'} (l : R.obj D ⟶ X),
      L.map a ≫ B.app D ≫ l = B.app C ≫ R.map a ≫ l := by
  intro D C a B L R X l
  exact (Category.assoc (L.map a) (B.app D) l).symm.trans
    ((congrArg (· ≫ l) (B.naturality a)).trans (Category.assoc (B.app C) (R.map a) l))

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
namespace WeilConjectures.PoincareDuality.TraceFK
local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency false

section
variable {U P Y U' P' Y' : Scheme.{0}}
variable (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
variable [IsOpenImmersion j] [IsOpenImmersion j']
variable {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
variable (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
variable (A : Ab.{1})

set_option backward.isDefEq.respectTransparency.types false in
/-- Pasting the inputs of the constant trace -/
theorem _root_.solution :
    let f := j ≫ p
    let f' := j' ≫ p'
    let H := higherDirectImage p 0
    let H' := higherDirectImage p' 0
    let J := shriek j
    let J' := shriek j'
    let S := const Y A
    let k := (shriekCartesianIso j i u j' hJ).hom
    let s := (sqPullIso f v f' u (hJ.paste_vert hP).w.symm).hom.app S
    let B := higherDirectImageBaseChangeNat hP 0
    let e := H'.map (k.app ((PB f).obj S) ≫ J'.map s)
    let q := H'.map (J'.map ((PB f').map (constIso v A).hom))
    (PB v).map (H.map (J.map (constIso f A).inv)) ≫
      B.app (J.obj ((PB f).obj S)) ≫ e ≫ q =
      B.app (J.obj (const U A)) ≫
        H'.map (k.app (const U A) ≫ J'.map (constIso u A).hom) ≫
        H'.map (J'.map (constIso f' A).inv) := by
  dsimp only
  have h := qfConst_transport_input j p hP A
    ((higherDirectImage p' 0).map
      ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj (const Y A)) ≫
        (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u
          (hJ.paste_vert hP).w.symm).hom.app (const Y A))) ≫
      (higherDirectImage p' 0).map
        ((shriek j').map ((PB (j' ≫ p')).map (constIso v A).hom)))
  have h' := qfConst_mapped_coefficient_square j p j' p' hJ hP A (higherDirectImage p' 0)
  exact h.trans (by
    simpa only [Functor.comp_map, Category.assoc] using
      (congrArg ((higherDirectImageBaseChangeNat hP 0).app ((shriek j).obj (const U A)) ≫ ·) h'))

end
end WeilConjectures.PoincareDuality.TraceFK
end

end
