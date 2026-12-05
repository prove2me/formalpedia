-- Prove2me | solution 1 for GlobalTheory.ThetaExtend.generic_spMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:59:43.902967+00:00
-- url     : https://prove2.me/submissions/44e84ceb-2124-4ee1-8d29-0221f2739490

import Mathlib
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIso
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_c9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoThrough
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_23.hex_7f.Thm_GlobalTheory_FrameMove_gs_spMap
import Theorems.hex_29.hex_dc.Thm_GlobalTheory_ThetaReal_fn_injective
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Y' Z : Scheme.{0}}
private theorem portHelper385c06b2784b (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) (a : Γ(X, U)) :
    gs f y U a = (Y.presheaf.germ (f ⁻¹ᵁ U) y h).hom ((f.app U).hom a) := by
  unfold gs
  exact dif_pos h
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end


section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Y' Z : Scheme.{0}}
private theorem portHelperae779fdfc24d (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) (a b : Γ(X, U)) :
    gs f y U (a * b) = gs f y U a * gs f y U b := by
  simp only [ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelper385c06b2784b f y U h, map_mul]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift

theorem solution {R Ω : Type} [CommRing R] [Field Ω] (φ : R →+* Ω) (hφ : Function.Injective φ)
    (frac : ∀ x : Ω, ∃ a b : R, x = φ a / φ b) (y : Sp Ω) :
    (∀ V : (Sp R).Opens, (V : Set (Sp R)).Nonempty → spMap φ y ∈ V) ∧
    (∀ t : (Sp Ω).presheaf.stalk y, ∃ a b : Γ(Sp R, ⊤), b ≠ 0 ∧ t * gs (spMap φ) y ⊤ b = gs (spMap φ) y ⊤ a) := by
  constructor
  · rintro V ⟨p, hp⟩
    refine Specializes.mem_open ?_ V.isOpen hp
    refine (PrimeSpectrum.le_iff_specializes _ _).1 fun a ha => ?_
    have h : φ a ∈ y.asIdeal := ha
    have := y.isPrime
    rw [Ideal.eq_bot_of_prime y.asIdeal, Ideal.mem_bot, map_eq_zero_iff φ hφ] at h
    exact h ▸ zero_mem _
  · intro t
    obtain ⟨U, hU, c, rfl⟩ := (Sp Ω).presheaf.germ_exist t
    obtain rfl : U = ⊤ := eq_top_iff.2 fun z _ => by rwa [Subsingleton.elim z y]
    obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv).2 c
    have key : ∃ a b : R, b ≠ 0 ∧ c * φ b = φ a := by
      obtain ⟨a, b, e⟩ := frac c
      by_cases hb : b = 0
      · exact ⟨0, 1, fun h => one_ne_zero (((map_one φ).symm.trans (congrArg φ h)).trans (map_zero φ)),
          by rw [e, hb]; simp⟩
      · exact ⟨a, b, hb, by rw [e, div_mul_cancel₀ _ ((map_ne_zero_iff φ hφ).2 hb)]⟩
    obtain ⟨a, b, hb, e⟩ := key
    refine ⟨fn a, fn b, fun h => hb (ThetaReal.fn_injective (h.trans (map_zero _).symm)), ?_⟩
    rw [FrameMove.gs_spMap, FrameMove.gs_spMap, ← e, map_mul, ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelperae779fdfc24d (𝟙 _) y ⊤ trivial]
    exact congrArg (· * _) (ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelper385c06b2784b (𝟙 _) y ⊤ trivial _).symm
