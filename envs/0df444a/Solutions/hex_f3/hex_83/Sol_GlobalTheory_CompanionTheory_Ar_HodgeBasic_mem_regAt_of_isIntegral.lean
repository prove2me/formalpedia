-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeBasic.mem_regAt_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:53:10.063157+00:00
-- url     : https://prove2.me/submissions/52ddcdc2-058d-4558-a3c6-e0d5e7b9c334

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeBasic
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.Ar.HodgeBasic
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    (hg : IsCptGen ξ) (all : ∀ q : X, genPt ξ ⤳ q) (hn : IsNormalScheme X) (q : Cpt ξ) {a : Ω}
    (ha : _root_.IsIntegral ℤ a) : a ∈ regAt ξ q := by
  have hgen : IsGenericPoint (genPt ξ) (Set.univ : Set X) :=
    Set.eq_univ_of_forall fun q => specializes_iff_mem_closure.1 (all q)
  have : IrreducibleSpace X :=
    { isPreirreducible_univ := hgen.isIrreducible.2, toNonempty := ⟨genPt ξ⟩ }
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := (hn x).1
    infer_instance
  have := isReduced_of_isReduced_stalk X
  have : AlgebraicGeometry.IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  have hgp : genericPoint X = genPt ξ := (genericPoint_spec X).eq hgen
  have key : ∀ (x : X) (_ : x = genericPoint X) (hs : x ⤳ genericPoint X),
      IsIso (X.presheaf.stalkSpecializes hs) := by
    rintro x rfl hs
    have : X.presheaf.stalkSpecializes hs = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
    rw [this]
    infer_instance
  have hsp : genPt ξ ⤳ genericPoint X := hgp ▸ specializes_rfl
  have := key _ hgp.symm hsp
  let e : X.functionField →+* Ω := (X.presheaf.stalkSpecializes hsp ≫ Scheme.stalkClosedPointTo ξ).hom
  have hs₁ : Function.Surjective (X.presheaf.stalkSpecializes hsp).hom :=
    ((ConcreteCategory.isIso_iff_bijective (X.presheaf.stalkSpecializes hsp)).1 inferInstance).2
  have he : Function.Surjective e := hg.bij.2.comp hs₁
  have hmap : ∀ x, genMap ξ q x = e (algebraMap (X.presheaf.stalk q.1) X.functionField x) := by
    intro x
    have h := TopCat.Presheaf.stalkSpecializes_comp X.presheaf hsp (genericPoint_specializes q.1)
    have h' := congrArg (fun m => (m ≫ Scheme.stalkClosedPointTo ξ).hom x) h
    exact h'.symm
  obtain ⟨b, rfl⟩ := he a
  have hb : _root_.IsIntegral ℤ b := by
    refine (isIntegral_algHom_iff e.toIntAlgHom e.injective).1 ha
  have := (hn q.1).2
  have hb' : _root_.IsIntegral (X.presheaf.stalk q.1) b := hb.tower_top
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hb'
  exact ⟨w, hmap w⟩
end GlobalTheory.CompanionTheory.Ar.HodgeBasic
