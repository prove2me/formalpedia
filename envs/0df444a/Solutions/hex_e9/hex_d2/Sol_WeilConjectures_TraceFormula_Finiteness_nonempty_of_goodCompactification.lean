-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.nonempty_of_goodCompactification
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:37:22.926403+00:00
-- url     : https://prove2.me/submissions/f730d8d3-215a-41dc-bfd1-3c12894a5f42

import Mathlib
import Definitions.hex_40.hex_28.Def_WeilConjectures_HigherDirectImage_CurveExtSec
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp
import Theorems.hex_5c.hex_3e.Thm_WeilConjectures_TraceFormula_Finiteness_steinEtale_of_etale
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.nonempty_of_goodCompactification`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]

/-- A good compactification yields an elementary fibration -/
theorem _root_.solution (hNF : NormalizationFiniteHyp)
    [Algebra.FiniteType K A] {a : A} (ha : a ≠ 0)
    (R : RadicialData K A a) (hG : GoodCompactification i0 p R.A')
    [AlgebraicGeometry.IsIntegral (XB i0 p R.A')]
    (hΓ : letI := ((Scheme.ΓSpecIso (.of R.A')).inv ≫ (hB i0 p R.A').appTop).hom.toAlgebra
      Algebra.Etale R.A' Γ(XB i0 p R.A', ⊤)) :
    Nonempty (ElemFibOfFiniteEtale K A i0 p) := by
  obtain ⟨hsm, Z, i, hci, hrange, hfin, het⟩ := hG
  have : Smooth (hB i0 p R.A') := hsm.smooth
  have : IsReduced (XB i0 p R.A') := HigherDirectImage.Curve.isReduced_of_smooth (hB i0 p R.A')
  have : IsReduced (U'B i0 p R.A') := isReduced_of_isOpenImmersion (toNormB i0 p R.A')
  have : IsFinite (πB i0 p R.A') := hNF K R.A' (pB i0 p R.A' ≫ jB i0 R.A')
  have : IsProper (hB i0 p R.A') := inferInstance
  obtain ⟨A'', _, _, hfin2, het2, h'', hfac, hgc⟩ := steinEtale_of_etale R.A' (hB i0 p R.A') hΓ
  let _ : Algebra K A'' := ((algebraMap R.A' A'').comp (algebraMap K R.A')).toAlgebra
  have : IsScalarTower K R.A' A'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType K A'' :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K R.A') inferInstance
  have hφ : Etale (Spec.map (CommRingCat.ofHom (algebraMap R.A' A''))) := by
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)]
    exact RingHom.etale_algebraMap.mpr het2
  have : SmoothOfRelativeDimension 1 h'' := by
    have : SmoothOfRelativeDimension 1
        (h'' ≫ Spec.map (CommRingCat.ofHom (algebraMap R.A' A''))) := hfac ▸ hsm
    exact smoothOfRelativeDimension_of_comp_etale 1 h''
      (Spec.map (CommRingCat.ofHom (algebraMap R.A' A'')))
  have : Smooth h'' := SmoothOfRelativeDimension.smooth 1 h''
  have : GeometricallyIntegral h'' := geometricallyIntegral_of_smooth_of_geometricallyConnected h''
  let πD : XB i0 p R.A' ⟶ P1 A'' :=
    (P1.isPullback_bcMap R.A' A'').lift (πB i0 p R.A') h'' hfac.symm
  have hπD : πD ≫ P1.bcMap R.A' A'' = πB i0 p R.A' := IsPullback.lift_fst _ _ _ _
  have : IsSeparated (P1.bcMap R.A' A'') :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (P1.isPullback_bcMap R.A' A'').flip
      inferInstance
  have : IsFinite πD := by
    have : IsFinite (πD ≫ P1.bcMap R.A' A'') := hπD ▸ inferInstance
    exact IsFinite.of_comp πD (P1.bcMap R.A' A'')
  let D : ElemFibData A'' :=
    { X := XB i0 p R.A', f := h'', π := πD, fac := IsPullback.lift_snd _ _ _ _ }
  have : IsFinite (i ≫ D.f) := by
    have : IsFinite ((i ≫ h'') ≫ Spec.map (CommRingCat.ofHom (algebraMap R.A' A''))) := by
      rw [Category.assoc, hfac]; exact hfin
    exact IsFinite.of_comp (i ≫ h'') (Spec.map (CommRingCat.ofHom (algebraMap R.A' A'')))
  have : Etale (i ≫ D.f) := by
    have : Etale ((i ≫ h'') ≫ Spec.map (CommRingCat.ofHom (algebraMap R.A' A''))) := by
      rw [Category.assoc, hfac]; exact het
    exact Etale.of_comp (i ≫ h'') (Spec.map (CommRingCat.ofHom (algebraMap R.A' A'')))
  have hO : openCompl i = (toNormB i0 p R.A').opensRange := by
    ext x
    change x ∈ (Set.range i)ᶜ ↔ x ∈ Set.range (toNormB i0 p R.A')
    rw [hrange, compl_compl]
  have hr : Set.range (jCompl i) = Set.range (toNormB i0 p R.A') := by
    rw [Scheme.Opens.range_ι, hO]; rfl
  let e := IsOpenImmersion.isoOfRangeEq (jCompl i) (toNormB i0 p R.A') hr
  have he : e.hom ≫ toNormB i0 p R.A' = jCompl i := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨⟨a, ha, R, A'', hfin2, het2, inferInstance, D, inferInstance, inferInstance, Z, i, hci,
    inferInstance, inferInstance, e, ?_⟩⟩
  refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
  · change jCompl i ≫ πD ≫ P1.bcMap R.A' A'' = _
    rw [hπD, ← he, Category.assoc, Scheme.Hom.toNormalization_fromNormalization, Category.assoc]
  · change (πD ≫ P1.bcMap R.A' A'') ⁻¹ᵁ (jB i0 R.A').opensRange = (jCompl i).opensRange
    rw [hπD, Scheme.Opens.opensRange_ι, hO, opensRange_toNormalization]

end WeilConjectures.TraceFormula.Finiteness
end

end
