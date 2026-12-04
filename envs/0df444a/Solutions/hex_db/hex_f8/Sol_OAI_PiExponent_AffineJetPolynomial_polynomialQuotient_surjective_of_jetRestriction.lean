-- Prove2me | solution 1 for OAI.PiExponent.AffineJetPolynomial.polynomialQuotient_surjective_of_jetRestriction
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:55:51.475364+00:00
-- url     : https://prove2.me/submissions/9bfc42f2-7262-4ec6-9cf2-a16cc696b2a5

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
namespace OAI

noncomputable section
namespace PiExponent.AffineJetSupport
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.BlowupJetSurjectivity
variable {X Y : Scheme}

private theorem map_bijective_of_eq {T : Type*} [Category T] [Quiver.IsThin T]
    (F : Tᵒᵖ ⥤ AddCommGrpCat) {U V : T}
    (h : U = V) (i : U ⟶ V) : Function.Bijective (F.map i.op) := by
  subst V
  have hi : i = 𝟙 U := Subsingleton.elim _ _
  subst i
  rw [op_id]
  erw [F.map_id]
  exact Function.bijective_id

theorem restriction_surjective_of_iso {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (h : Function.Surjective (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)) :
    Function.Surjective (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  intro s
  obtain ⟨t, ht⟩ := h (e.hom.app U s)
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).surjective t
  refine ⟨r, (ConcreteCategory.bijective_of_isIso (e.hom.app U)).injective ?_⟩
  have hn := CategoryTheory.congr_fun
    (e.hom.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op) r
  change e.hom.app U (M.presheaf.map _ r) = N.presheaf.map _ (e.hom.app ⊤ r) at hn
  rw [hn, hr, ht]

theorem pushforward_restriction_bijective (f : Y ⟶ X) (M : Y.Modules) (U : X.Opens)
    (hU : f ⁻¹ᵁ U = ⊤) :
    Function.Bijective (((Scheme.Modules.pushforward f).obj M).presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op) := by
  rw [Scheme.Modules.pushforward_obj_presheaf_map]
  have he : f ⁻¹ᵁ U = f ⁻¹ᵁ (⊤ : X.Opens) := by simp [hU]
  exact map_bijective_of_eq M.presheaf he _

theorem subscheme_preimage_eq_top (I : X.IdealSheafData) (U : X.Opens)
    (hs : (I.support : Set X) ⊆ U) : I.subschemeι ⁻¹ᵁ U = ⊤ := by
  apply top_unique
  intro x hx
  apply hs
  rw [← I.range_subschemeι]
  exact ⟨x, rfl⟩

theorem twistedQuotient_restriction_surjective (I : X.IdealSheafData)
    (A : LineBundle X) (n : ℕ) (U : X.Opens)
    (hs : (I.support : Set X) ⊆ U) :
    Function.Surjective (((moduleTwistFunctor A n).obj (jetQuotient I)).presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op) := by
  apply restriction_surjective_of_iso
    (ProjectionFormula.twistIso I.subschemeι (PiExponentSeshadri.IdealModule.unit I.subscheme) A n).symm U
  exact (pushforward_restriction_bijective I.subschemeι _ U
    (subscheme_preimage_eq_top I U hs)).surjective

theorem globalQuotientValue_surjective (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (U : X.affineOpens) (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (hs : (I.support : Set X) ⊆ U.1) :
    Function.Surjective (globalQuotientValue I A n U e) :=
  (localQuotientEquiv I A n U e).surjective.comp
    ((twistedQuotient_restriction_surjective I A n U.1 hs).comp
      (moduleSectionEquiv ((moduleTwistFunctor A n).obj (jetQuotient I))).surjective)

end PiExponent.AffineJetSupport
end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.AffineJetQuotient
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.BlowupJetSurjectivity PiExponent.AffineJetSupport
variable {X : Scheme}

theorem localQuotientEquiv_apply (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (U : X.affineOpens) (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (s : Γ((moduleTwistFunctor A n).obj (jetQuotient I),U.1)) :
    localQuotientEquiv I A n U e s =
      (I.subschemeObjIso U).hom ((untwistSectionsIso A U.1 e n (jetQuotient I)).hom s) := rfl

theorem globalQuotientValue_jetRestriction (I : X.IdealSheafData)
    (A : LineBundle X) (n : ℕ) (U : X.affineOpens)
    (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (s : GlobalSections X (modulePow X A.sheaf n)) :
    globalQuotientValue (I^n) A n U e (jetRestriction I A n s) =
      Ideal.Quotient.mk ((I^n).ideal U) (globalSectionCoefficient A n U e s) := by
  unfold globalQuotientValue
  erw [moduleSectionEquiv_apply, section_value_natural, localQuotientEquiv_apply]
  let q := PiExponentSeshadri.IdealModule.structureMap (I^n).subschemeι
  let t := s ≫ (moduleTwistUnitIso A n).inv
  change ((I^n).subschemeObjIso U).hom
    ((untwistSectionsIso A U.1 e n (jetQuotient (I^n))).hom
      (((moduleTwistFunctor A n).map q).app U.1 (t.app U.1 (1 : Γ(X,U.1))))) = _
  have hn := CategoryTheory.congr_fun (untwistSectionsIso_natural A U.1 e n q)
    (t.app U.1 (1 : Γ(X,U.1)))
  change (untwistSectionsIso A U.1 e n (jetQuotient (I^n))).hom
      (((moduleTwistFunctor A n).map q).app U.1 (t.app U.1 (1 : Γ(X,U.1)))) =
    q.app U.1 ((untwistSectionsIso A U.1 e n (structureSheaf X)).hom (t.app U.1 (1 : Γ(X,U.1)))) at hn
  rw [hn]
  change ((I^n).subschemeObjIso U).hom
    ((I^n).subschemeι.app U.1 (globalSectionCoefficient A n U e s)) = _
  rw [Scheme.IdealSheafData.subschemeι_app]
  exact ((I^n).subschemeObjIso U).inv_hom_id_apply _

theorem coefficient_quotient_surjective_of_jetRestriction
    (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ) (U : X.affineOpens)
    (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (hs : ((I^n).support : Set X) ⊆ U.1)
    (hjet : Function.Surjective (jetRestriction I A n)) :
    Function.Surjective (fun s : GlobalSections X (modulePow X A.sheaf n) =>
      Ideal.Quotient.mk ((I^n).ideal U) (globalSectionCoefficient A n U e s)) := by
  intro q
  obtain ⟨t, ht⟩ := globalQuotientValue_surjective (I^n) A n U e hs q
  obtain ⟨s, rfl⟩ := hjet t
  exact ⟨s, (globalQuotientValue_jetRestriction I A n U e s).symm.trans ht⟩

end PiExponent.AffineJetQuotient
end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.AffineJetPolynomial
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.BlowupJetSurjectivity PiExponent.AffineJetSupport PiExponent.AffineJetQuotient
open PiExponent.ExceptionalAffineChart
open PiExponentSeshadri.IdealPullback
variable {X : Scheme} {R : Type} [CommRing R]

theorem map_ideal_functionsOnOpenEquiv (I : X.IdealSheafData)
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (J : Ideal R) (hJ : I.comap j = specIdeal J) :
    (I.ideal (chartOpen j)).map (functionsOnOpenEquiv j).toRingHom = J := by
  let : IsAffine j.opensRange.toScheme := isAffineOpen_opensRange j
  change (I.ideal (chartOpen j)).map
    ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp
      (j.isoOpensRange.hom.appTop.hom.comp (chartOpen j).1.topIso.inv.hom)) = J
  dsimp +instances only [chartOpen]
  rw [← Ideal.map_map, ← Ideal.map_map]
  erw [← comap_ι_top I (chartOpen j)]
  erw [← comap_top (I.comap j.opensRange.ι) j.isoOpensRange.hom]
  rw [← Scheme.IdealSheafData.comap_comp]
  change ((I.comap (j.isoOpensRange.hom ≫ j.opensRange.ι)).ideal
    ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom = J
  rw [j.isoOpensRange_hom_ι, hJ, specIdeal_top, Ideal.map_map]
  have he : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom = RingHom.id _ := by
    apply RingHom.ext
    intro r
    exact (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id_apply r
  rw [he, Ideal.map_id]

theorem _root_.PiBaseBProof.OAI_PiExponent_AffineJetPolynomial_polynomialQuotient_surjective_of_jetRestriction
    (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (e : A.sheaf.restrict (chartOpen j).1.ι ≅ structureSheaf (chartOpen j).1.toScheme)
    (J : Ideal R) (hJ : I.comap j = specIdeal J)
    (hs : ((I^n).support : Set X) ⊆ j.opensRange)
    (hjet : Function.Surjective (jetRestriction I A n)) :
    Function.Surjective (fun s : GlobalSections X (modulePow X A.sheaf n) =>
      Ideal.Quotient.mk (J^n) (polynomialCoefficient j A n e s)) := by
  have hpow : (I^n).comap j = specIdeal (J^n) := by
    rw [comap_pow, hJ, specIdeal_pow]
  have hmap := map_ideal_functionsOnOpenEquiv (I^n) j (J^n) hpow
  have hsource := coefficient_quotient_surjective_of_jetRestriction I A n (chartOpen j) e hs hjet
  intro q
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨s, hs⟩ := hsource (Ideal.Quotient.mk ((I^n).ideal (chartOpen j))
    ((functionsOnOpenEquiv j).symm P))
  refine ⟨s, Ideal.Quotient.eq.mpr ?_⟩
  have hs' := (Ideal.Quotient.eq (R := Γ(X,(chartOpen j).1))
    (I := (I^n).ideal (chartOpen j))).mp hs
  have hm := Ideal.mem_map_of_mem (functionsOnOpenEquiv j).toRingHom hs'
  erw [hmap] at hm
  let c : Γ(X,j.opensRange) := globalSectionCoefficient A n (chartOpen j) e s
  change (functionsOnOpenEquiv j) (c - (functionsOnOpenEquiv j).symm P) ∈ J^n at hm
  rw [(functionsOnOpenEquiv j).map_sub] at hm
  simpa only [RingEquiv.apply_symm_apply, polynomialCoefficient, c] using hm

end PiExponent.AffineJetPolynomial
end

end OAI

theorem solution : type_of% @PiBaseBProof.OAI_PiExponent_AffineJetPolynomial_polynomialQuotient_surjective_of_jetRestriction := @PiBaseBProof.OAI_PiExponent_AffineJetPolynomial_polynomialQuotient_surjective_of_jetRestriction
