-- Prove2me | solution 1 for WeilConjectures.CurveTrace.constructible_stalk_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:59:39.194019+00:00
-- url     : https://prove2.me/submissions/731ab19d-0f1d-4b95-b6bf-8efc79614969

import Mathlib
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Definitions.hex_68.hex_08.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy3
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.constructible_stalk_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X) (hF : IsConstructibleTorsion F)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

include hF in
/-- Stalks of constructible sheaves are finite -/
theorem _root_.solution : Finite ((sf (Scheme.pointSmallEtale s)).obj F) := by
  let H := (smallEtalePullback s).obj F
  letI : Finite (H.H 0) := finite_H_zero_constructible_field (isConstructibleTorsion_pullback s hF)
  let e : H.H 0 ≃+ ToType (CompactSupportModel.sectionsFunctor.obj H) := Ext.addEquiv₀
  letI : Finite (CompactSupportModel.sectionsFunctor.obj H) := Finite.of_equiv _ e.toEquiv
  letI : Finite ((sf (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω))))).obj H) :=
    Finite.of_equiv _ (sepClosedGlobalFibreIso Ω H).addCommGroupIsoToAddEquiv.toEquiv
  let j := (sheafFiberPullbackIso s (𝟙 (Spec (.of Ω)))).app F
  have he : Finite ((sf (Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω))) ≫ s))).obj F) :=
    Finite.of_equiv ((sf (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω))))).obj H)
      j.symm.addCommGroupIsoToAddEquiv.toEquiv
  simpa only [Category.id_comp] using he
end WeilConjectures.CurveTrace
end

end
