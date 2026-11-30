-- Prove2me | solution 1 for UpperTheory.Cb.FilteredPoints.sys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:00:02.70331+00:00
-- url     : https://prove2.me/submissions/b5ace7e8-da76-465e-bab1-1ceda02baf4e

import Mathlib
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Definitions.hex_01.hex_00.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SepClosedPointFilteredEtaleColimit
import Theorems.hex_63.hex_40.Thm_UpperTheory_Cb_FilteredPoints_cof_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open UpperTheory UpperTheory.Cb UpperTheory.Cb.FilteredPoints
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]
namespace UpperTheory.Cb.FilteredPoints
theorem _root_.solution (R : CommRingCat.{0}) (p : PrimeSpectrum R) (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra R Ω] (hk : RingHom.ker (algebraMap R Ω) = p.asIdeal) :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ CommRingCat.{0})
      (u : ∀ j, R ⟶ D.obj j),
      (∀ {j j' : J} (g : j ⟶ j'), u j ≫ D.map g = u j') ∧ (∀ j, (u j).hom.Etale) ∧
      (∀ j, ∃ q : PrimeSpectrum (D.obj j), q.comap (u j).hom = p) ∧
      ∃ (c : Cocone D), Nonempty (IsColimit c) ∧ LateralTheory.E.LeafSHSysPf.Cof D c := by
  refine ⟨Pt R Ω, inferInstance, inferInstance, D,
    fun X => CommRingCat.ofHom (algebraMap R X.A), ?_, ?_, ?_,
    colimit.cocone D, ⟨colimit.isColimit D⟩, ?_⟩
  · intro j j' g
    ext x
    exact g.1.commutes x
  · intro j
    exact (RingHom.etale_algebraMap (R := R) (S := j.A)).2 j.et
  · intro X
    refine ⟨⟨RingHom.ker X.ψ.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro x
    rw [← hk]
    show X.ψ (algebraMap R X.A x) = 0 ↔ algebraMap R Ω x = 0
    rw [X.ψ.commutes]
  · let ω : (colimit.cocone (D (R := R) (Ω := Ω))).pt →+* Ω := ((colimit.isColimit D).desc tc).hom
    have hω : ∀ X : Pt R Ω, ω.comp ((colimit.cocone D).ι.app X).hom = X.ψ.toRingHom := fun X => by
      have := (colimit.isColimit (D (R := R) (Ω := Ω))).fac tc X
      exact congrArg CommRingCat.Hom.hom this
    refine ⟨Ω, inferInstance, inferInstance, ω, ?_⟩
    intro j E i1 i2 i3 ψ h
    obtain ⟨Y, g, φ, h1, h2⟩ := @cof_step R Ω _ _ _ j E i1 i2 i3 ψ (h.trans (hω j))
    refine ⟨Y, g, φ, h1, ?_⟩
    ext x
    exact (RingHom.congr_fun (hω Y) (φ x)).trans (RingHom.congr_fun h2 x)
end UpperTheory.Cb.FilteredPoints
