-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.small_descent_H1_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:55.755245+00:00
-- url     : https://prove2.me/submissions/45e98b63-e7a9-476d-bd50-007aa973bf10

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_c9.hex_46.Thm_GlobalTheory_Cris_SmallDescent_Gen_sep
import Theorems.hex_f1.hex_48.Thm_GlobalTheory_Cris_SmallDescent_Gen_glue
import Theorems.hex_e6.hex_26.Thm_GlobalTheory_Cris_SmallDescent_sep
import Theorems.hex_4d.hex_a2.Thm_GlobalTheory_Cris_SmallDescent_glue
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_23.hex_5c.Thm_GlobalTheory_Cris_ev_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
variable {K : Type} {U : K → X.Opens}
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution (hU : ⨆ i, U i = ⊤) :
    Function.Injective (CoefMap.restrict (O κ s) (IsSmall κ s U).ι).pull1 := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨f, rfl⟩ := H1.mk_surjective _ c
  obtain ⟨g, hg⟩ := H1.mk_eq_zero.1 hc
  let g' : ∀ S : Thick κ s, IsSmall κ s U S → S.B := fun S h ↦ g ⟨S, h⟩
  have hg' : ∀ (S S' : Thick κ s) (u : S ⟶ S') h h', g' S' h' - u.φ (g' S h) = ev f u :=
    fun S S' u h h' ↦ congrFun (congrFun (congrFun hg ⟨S, h⟩) ⟨S', h'⟩) ⟨u⟩
  choose t ht using fun T : Thick κ s ↦ glue hU (T := T) (fun S a h ↦ g' S h - ev f a)
    fun S S' a u h h' ↦ by rw [map_sub, ev_comp, ← hg' S S' u h h']; ring
  refine H1.mk_eq_zero.2 ⟨t, ?_⟩
  funext T T' φ
  change t T' - φ.φ (t T) = ev f φ
  refine sep hU fun S a h ↦ ?_
  rw [map_sub, ← Thick.comp_φ, ht _ _ _ h, ht _ _ _ h, ev_comp]
  ring
end GlobalTheory.Cris.SmallDescent
