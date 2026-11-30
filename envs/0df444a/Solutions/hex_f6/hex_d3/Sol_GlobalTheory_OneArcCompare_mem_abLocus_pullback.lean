-- Prove2me | solution 1 for GlobalTheory.OneArcCompare.mem_abLocus_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:14:43.569348+00:00
-- url     : https://prove2.me/submissions/091f3951-bcdc-4663-8f6e-5330b3473ad1

import Mathlib
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_44.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FractionGeneratorsArcs
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneArcCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.FractionGeneratorsArcs
namespace GlobalTheory.OneArcCompare
theorem _root_.solution {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G]
    (hG : IsSemiAbelian G) {f : S' ⟶ S} {φ : G'.left ⟶ G.left} (h : IsPullback φ G'.hom G.hom f) (x : S') :
    f x ∈ abLocus G ↔ x ∈ abLocus G' := by
  have key : ∀ {T : Scheme.{0}} (t : T ⟶ S'),
      IsProper (pullback.snd G'.hom t) ↔ IsProper (pullback.snd G.hom (t ≫ f)) := by
    intro T t
    have hp := (IsPullback.of_hasPullback G'.hom t).paste_horiz h
    have e := hp.isoPullback_hom_snd
    constructor
    · intro _
      rw [← hp.isoPullback_inv_snd]; infer_instance
    · intro _
      rw [← e]; infer_instance
  constructor
  · intro hx K _ _ t ⟨p, hp⟩
    exact (key t).2 (hx K (t ≫ f) ⟨p, by rw [← hp]; simp⟩)
  · intro hx
    let K := AlgebraicClosure (S'.residueField x)
    let t : Sp K ⟶ S' := Spec.map (CommRingCat.ofHom (algebraMap (S'.residueField x) K)) ≫ S'.fromSpecResidueField x
    have p : Sp K := (default : PrimeSpectrum K)
    have ht : t p = x := Scheme.fromSpecResidueField_apply x _
    exact abLocusOne S G hG K (t ≫ f) ((key t).1 (hx K t ⟨p, ht⟩)) ⟨p, congrArg (fun z => f z) ht⟩
end GlobalTheory.OneArcCompare
