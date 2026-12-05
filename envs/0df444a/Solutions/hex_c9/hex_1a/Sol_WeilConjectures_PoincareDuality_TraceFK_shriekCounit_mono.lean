-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.shriekCounit_mono
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:27.923884+00:00
-- url     : https://prove2.me/submissions/791530ed-54ba-4044-ad5d-47be2342a014

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Theorems.hex_7a.hex_f8.Thm_WeilConjectures_Etale_TraceFlat_isIso_shriekCounit_stalk
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.shriekCounit_mono`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem shriekCounit_mono_stalk {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (H : SmallEtaleAbelianSheaf X) {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ X) :
    Mono ((Scheme.pointSmallEtale s).sheafFiber.map ((shriekAdj j).counit.app H)) := by
  by_cases hs : s default ∈ Set.range j
  · have hsub : Set.range s ⊆ Set.range j := by
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x default]
      exact hs
    let v := IsOpenImmersion.lift j s hsub
    have hv : v ≫ j = s := IsOpenImmersion.lift_fac _ _ _
    have hi := isIso_shriekCounit_stalk j v H
    have hm : Mono ((Scheme.pointSmallEtale (v ≫ j)).sheafFiber.map ((shriekAdj j).counit.app H)) :=
      inferInstance
    exact (congrArg (fun t ↦ Mono ((Scheme.pointSmallEtale t).sheafFiber.map
      ((shriekAdj j).counit.app H))) hv).mp hm
  · exact (isZero_shriekStalkOffOpen j s hs ((restr j).obj H)).mono _

set_option backward.isDefEq.respectTransparency.types false in

/-- The counit of extension by zero is a monomorphism -/
theorem _root_.solution {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (H : SmallEtaleAbelianSheaf X) : Mono ((shriekAdj j).counit.app H) := by
  have hX := isConservative_pointSmallEtale_ulift (fun x : X ↦ algPt X x) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, algPt_default _ x⟩)
  have hm : ∀ Φ : (ObjectProperty.ofObj fun x : X ↦
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt X x))).FullSubcategory,
      Mono (Φ.obj.sheafFiber (A := Ab.{1}).map ((shriekAdj j).counit.app H)) := by
    rintro ⟨_, ⟨x⟩⟩
    change Mono ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt X x))).sheafFiber.map
      ((shriekAdj j).counit.app H))
    rw [mono_map_iff_of_iso (sheafFiberUliftIso _)]
    exact shriekCounit_mono_stalk j H (algPt X x)
  exact (hX.jointlyReflectMonomorphisms Ab.{1}).mono _

end WeilConjectures.PoincareDuality.TraceFK
end

end
