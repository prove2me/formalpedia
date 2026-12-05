-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.isZero_fiber_higherDirectImage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:24:20.080169+00:00
-- url     : https://prove2.me/submissions/7296a5e8-c83e-4a94-9934-fd6f9389fe2b

import Mathlib
import Definitions.hex_7f.hex_af.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanish
import Definitions.hex_12.hex_59.Def_WeilConjectures_TraceFormula_AdditivityProjStalkHeavy
import Theorems.hex_83.hex_b9.Thm_WeilConjectures_TraceFormula_Additivity_isZero_of_geomPt_fibers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.isZero_fiber_higherDirectImage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.TraceFormula.Glue.sheafFiber_additive_RfV

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open FiniteFields.Etale Opposite Abelian ZeroObject
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Ab

variable {X Y Z : Scheme.{0}} (g : X ⟶ Y) (iZ : Z ⟶ Y)

variable {g iZ}

/-- Higher direct images vanish over a closed subset -/
theorem _root_.solution {k : Type} [Field k] [PerfectField k]
    (hg : LocallyProjective k g) {G : SmallEtaleAbelianSheaf X} (hG : VanishOver g iZ G) (q : ℕ)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z) :
    IsZero ((Scheme.pointSmallEtale (z ≫ iZ)).sheafFiber (A := Ab.{1}).obj
      ((higherDirectImage g q).obj G)) := by
  have hsub : Subsingleton (Spec (.of Ω)) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  obtain ⟨⟨m, hm, hGm⟩, hG0⟩ := hG
  let s := z ≫ iZ
  obtain ⟨A, _, _, _, u, _, N, jP, _, ⟨y, hy⟩, hj⟩ := hg (s default)
  have hr : Set.range s ⊆ Set.range u := by
    rintro _ ⟨w, rfl⟩
    exact ⟨y, by rw [hy, Subsingleton.elim w default]⟩
  let s' := IsOpenImmersion.lift u s hr
  have hs' : s' ≫ u = s := IsOpenImmersion.lift_fac u s hr
  let pU := pullback.fst u g
  let g' := pullback.snd u g
  suffices H : IsZero ((Scheme.pointSmallEtale s').sheafFiber (A := Ab.{1}).obj
      ((higherDirectImage pU q).obj ((restr g').obj G))) by
    have e : (Scheme.pointSmallEtale (s' ≫ u)).sheafFiber (A := Ab.{1}).obj
        ((higherDirectImage g q).obj G) ≅ (Scheme.pointSmallEtale s').sheafFiber (A := Ab.{1}).obj
          ((higherDirectImage pU q).obj ((restr g').obj G)) :=
      (sheafFiberPullbackIso u s').app _ ≪≫
        ((Scheme.pointSmallEtale s').sheafFiber (A := Ab.{1})).mapIso
          (((restrIsoPullback u).app _).symm ≪≫ higherDirectImageRestrIso u g q G)
    have H' := H.of_iso e
    rwa [hs'] at H'
  have hres : m • 𝟙 ((restr g').obj G) = 0 := by
    rw [← (restr g').map_id, ← Functor.map_nsmul, hGm, Functor.map_zero]
  obtain ⟨e⟩ := projStalkHyp k A (pullback u g) pU N jP hj _ s' q ((restr g').obj G)
    (LambdaInj.isTorsionSheaf_of_nsmul_id hm hres)
  have hz : IsZero ((smallEtalePullback (fibreκι pU s')).obj ((restr g').obj G)) := by
    apply isZero_of_geomPt_fibers
    intro t
    let x := geomPt _ t ≫ fibreκι pU s'
    refine IsZero.of_iso ?_ ((sheafFiberPullbackIso (fibreκι pU s') (geomPt _ t)).app _).symm
    refine IsZero.of_iso ?_ (((Scheme.pointSmallEtale x).sheafFiber (A := Ab.{1})).mapIso
      ((restrIsoPullback g').app G))
    refine IsZero.of_iso ?_ ((sheafFiberPullbackIso g' x).app G).symm
    refine hG0 _ (x ≫ g') ⟨z default, ?_⟩
    have h1 : g ((x ≫ g') default) = u (pU (x default)) := by
      rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply g' g, ← pullback.condition,
        Scheme.Hom.comp_apply]
    have h2 : pU (x default) = s' default := by
      rw [Scheme.Hom.comp_apply]
      exact fibreκι_apply pU s' _
    rw [h1, h2]
    show iZ (z default) = u (s' default)
    rw [← Scheme.Hom.comp_apply s' u, hs']
    exact (Scheme.Hom.comp_apply z iZ default).symm
  have := ext_subsingleton_of_isZero
    (freeSheaf (smallEtaleSiteTopology (fibreκ pU s')) (topEtale _)) hz q
  have : Subsingleton (ToType ((Scheme.pointSmallEtale s').sheafFiber.obj
      ((higherDirectImage pU q).obj ((restr g').obj G)))) := e.injective.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

end Ab

end WeilConjectures.TraceFormula.Glue
end

end
