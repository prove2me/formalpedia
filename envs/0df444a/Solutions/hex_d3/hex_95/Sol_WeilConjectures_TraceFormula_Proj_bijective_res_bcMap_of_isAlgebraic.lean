-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.bijective_res_bcMap_of_isAlgebraic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:56:04.967165+00:00
-- url     : https://prove2.me/submissions/446a3cbc-7f71-489d-afea-71595f5d0062

import Mathlib
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine
import Theorems.hex_01.hex_04.Thm_WeilConjectures_HigherDirectImage_Res_bijective_res_of_universalHomeo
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
# Solution of `WeilConjectures.TraceFormula.Proj.bijective_res_bcMap_of_isAlgebraic`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

/-- Cohomology of the projective line is invariant under algebraic extension -/
theorem _root_.solution (κ κ' : Type) [Field κ] [Field κ'] [IsSepClosed κ]
    [Algebra κ κ'] [Algebra.IsAlgebraic κ κ'] (F : SmallEtaleAbelianSheaf (P1 κ)) (q : ℕ) :
    Function.Bijective (GabberAffine.res (P1.bcMap κ κ') F q) := by
  have hI : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))) :=
    IsIntegralHom.SpecMap_iff.2 fun x ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := κ) (x : κ')).isIntegral
  have hU : UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))) := by
    refine ((tfae_universallyInjective _).out 0 1).2 ?_
    intro K _ a b h
    dsimp only at h
    rw [← Spec.map_preimage a, ← Spec.map_preimage b, ← Spec.map_comp, ← Spec.map_comp] at h
    rw [← Spec.map_preimage a, ← Spec.map_preimage b]
    congr 1
    have hf : (Spec.preimage a).hom.comp (algebraMap κ κ') =
        (Spec.preimage b).hom.comp (algebraMap κ κ') :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    exact CommRingCat.hom_ext (IsPurelyInseparable.injective_comp_algebraMap κ κ' K hf)
  have hS : Surjective (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))) :=
    ⟨fun _ ↦ ⟨⟨⊥, Ideal.isPrime_bot⟩, Subsingleton.elim _ _⟩⟩
  have hP := P1.isPullback_bcMap κ κ'
  have : IsIntegralHom (P1.bcMap κ κ') :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) hP.flip hI
  have : UniversallyInjective (P1.bcMap κ κ') :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) hP.flip hU
  have : Surjective (P1.bcMap κ κ') := MorphismProperty.of_isPullback (P := @Surjective) hP.flip hS
  exact HigherDirectImage.Res.bijective_res_of_universalHomeo _ F q

section Geom

variable {W Y : Scheme.{0}}
  {f : Y ⟶ W}
  [QuasiCompact f]
  [QuasiSeparated f]
  {q : Y ⟶ P1 (ULift.{0} ℤ)}
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

variable {W' Y' : Scheme.{0}}
  {f' : Y' ⟶ W'}
  [QuasiCompact f']
  [QuasiSeparated f']
  {g : W' ⟶ W}
  {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

end Geom

end WeilConjectures.TraceFormula.Proj
end

end
