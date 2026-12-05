-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.bijective_resGabberAffine_of_bc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:33.870746+00:00
-- url     : https://prove2.me/submissions/a047326b-dd52-4d45-9a84-47db7d610913

import Mathlib
import Definitions.hex_a8.hex_3b.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy3
import Definitions.hex_11.hex_8b.Def_WeilConjectures_TraceFormula_ProjResGlueHeavy
import Theorems.hex_c7.hex_68.Thm_WeilConjectures_TraceFormula_Proj_bijective_of_iso_source
import Theorems.hex_92.hex_21.Thm_WeilConjectures_TraceFormula_Proj_bijective_res_of_bc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.bijective_resGabberAffine_of_bc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Shift

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]

variable {Φ}

end Shift

section Gabber

open Abelian DerivedCategory

universe w w' t t' u u' v v'

variable {𝒜 : Type u}
  [Category.{v} 𝒜]
  [Abelian 𝒜]
  [HasExt.{w} 𝒜]
  [HasDerivedCategory.{t} 𝒜]
  {ℬ : Type u'}
  [Category.{v'} ℬ]
  [Abelian ℬ]
  [HasExt.{w'} ℬ]
  [HasDerivedCategory.{t'} ℬ]
  (R : 𝒜 ⥤ ℬ)
  [R.Additive]
  [PreservesFiniteLimits R]
  [PreservesFiniteColimits R]

end Gabber

section TExact

open DerivedCategory

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* ℬ] [Abelian ℬ]
  [HasDerivedCategory ℬ] (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

end TExact

section Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale DerivedCategory

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section BC

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include R' ψ hψ in

/-- Restriction is bijective when base change holds -/
theorem _root_.solution (hbc : ∀ q, IsIso (higherDirectImageBaseChange h q F))
    (hX : ΦGood (res g) (VT (topEtale X)) (Q.obj ((cxPush f).obj R.cochainComplex))) (q : ℕ) :
    Function.Bijective (GabberAffine.res g' F q) := by
  have : QuasiIso (ψZ (smallEtalePullback g') R R' ψ) := quasiIso_ψZ R R' ψ hψ
  have := quasiIso_bcCx h R R' ψ hψ hbc
  let I := R.cochainComplex⟦(q : ℤ)⟧
  let J := R'.cochainComplex⟦(q : ℤ)⟧
  have : I.IsStrictlyGE (-q) := R.cochainComplex.isStrictlyGE_shift 0 q (-q) (by omega)
  have : J.IsStrictlyGE (-q) := R'.cochainComplex.isStrictlyGE_shift 0 q (-q) (by omega)
  have : ∀ n, Injective (I.X n) := fun n ↦
    inferInstanceAs (Injective (R.cochainComplex.X (n + q)))
  have : ∀ n, Injective (J.X n) := fun n ↦
    inferInstanceAs (Injective (R'.cochainComplex.X (n + q)))
  have : QuasiIso (ρq R R' ψ q) := inferInstance
  have : QuasiIso (bcCx h I ≫ (cxPush f').map (ρq R R' ψ q)) := by
    rw [bcCx_shift]
    infer_instance
  have hX' : Function.Bijective (mapHom (res g) (VT (topEtale X)) (Q.obj ((cxPush f).obj I))) := by
    let e : (Q.obj ((cxPush f).obj R.cochainComplex))⟦(q : ℤ)⟧ ≅ Q.obj ((cxPush f).obj I) :=
      (Q.commShiftIso (q : ℤ)).symm.app _ ≪≫
        Q.mapIso (((cxPush f).commShiftIso (q : ℤ)).symm.app _)
    exact bijective_of_iso e (bijective_of_iso_source _ ((shiftFunctorZero _ ℤ).app _) (hX 0 q))
  have hT : IsTerminal (topEtale X) := termIsTerminal X
  have hY := bijective_res_of_bc h (topEtale X) I J (ρq R R' ψ q) hT (-q) (-q) hX'
  rw [bijective_resGabberAffine_iff]
  let u : (smallEtaleBaseChange f).obj (topEtale X) ≅ topEtale Y :=
    (IsTerminal.isTerminalObj _ _ hT).uniqueUpToIso (termIsTerminal Y)
  let eS : VT ((smallEtaleBaseChange f).obj (topEtale X)) ≅ VT (topEtale Y) :=
    Q.mapIso ((HomologicalComplex.single _ _ 0).mapIso ((freeSheafFunctor _).mapIso u))
  let eT : Q.obj I ≅ ((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧ :=
    (Q.commShiftIso (q : ℤ)).app R.cochainComplex ≪≫ (shiftFunctor _ (q : ℤ)).mapIso
      ((asIso (Q.map R.ι')).symm ≪≫ ((singleFunctorIsoCompQ _ 0).app F).symm)
  exact bijective_of_iso eT (bijective_of_iso_source _ eS hY)

end BC

end Etale

end WeilConjectures.TraceFormula.Proj
end

end
