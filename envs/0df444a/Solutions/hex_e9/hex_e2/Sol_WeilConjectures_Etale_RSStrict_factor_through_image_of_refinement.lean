-- Prove2me | solution 1 for WeilConjectures.Etale.RSStrict.factor_through_image_of_refinement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:19:34.509691+00:00
-- url     : https://prove2.me/submissions/88201104-119c-4052-b873-5133774509c5

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSStrict.factor_through_image_of_refinement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.RSStrict

/-- A factorization through the image transfers to a refinement -/
theorem _root_.solution {C : Type*} [Category* C] [Abelian C]
    {P Q M A : C} (f : P ⟶ M) (g : Q ⟶ M) (h : P ⟶ Q) (w : h ≫ g = f)
    (τ : M ⟶ A) [IsIso (Limits.image.ι g ≫ τ)] [Epi (f ≫ τ)] :
    IsIso (Limits.image.ι f ≫ τ) ∧ ∃ β : A ⟶ M, Mono β ∧ (f ≫ τ) ≫ β = f := by
  let e : MonoFactorisation f :=
    { I := Limits.image g
      m := Limits.image.ι g
      e := h ≫ factorThruImage g
      fac := by rw [Category.assoc, Limits.image.fac, w] }
  let i := Limits.image.lift e
  have hi : i ≫ Limits.image.ι g = Limits.image.ι f := Limits.image.lift_fac e
  have hm : Mono i := mono_of_mono_fac hi
  let τf := Limits.image.ι f ≫ τ
  have : Mono τf := by
    change Mono (Limits.image.ι f ≫ τ)
    rw [← hi, Category.assoc]
    infer_instance
  have hτf : factorThruImage f ≫ τf = f ≫ τ := by
    dsimp only [τf]
    rw [← Category.assoc, Limits.image.fac]
  have : Epi τf := epi_of_epi_fac hτf
  let : IsIso τf := isIso_of_mono_of_epi τf
  refine ⟨inferInstanceAs (IsIso τf), inv τf ≫ Limits.image.ι f, inferInstance, ?_⟩
  rw [← hτf, Category.assoc, IsIso.hom_inv_id_assoc, Limits.image.fac]

end WeilConjectures.Etale.RSStrict
end

end
