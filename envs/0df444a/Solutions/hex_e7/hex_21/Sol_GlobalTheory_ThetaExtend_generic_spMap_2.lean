-- Prove2me | solution 2 for GlobalTheory.ThetaExtend.generic_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:18:05.419254+00:00
-- url     : https://prove2.me/submissions/31671880-7c03-493d-8bd4-c6186cb73c16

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
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_23.hex_7f.Thm_GlobalTheory_FrameMove_gs_spMap
import Theorems.hex_29.hex_dc.Thm_GlobalTheory_ThetaReal_fn_injective
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
namespace GlobalTheory.ThetaExtend
theorem _root_.solution {R Ω : Type} [CommRing R] [Field Ω] (φ : R →+* Ω) (hφ : Function.Injective φ)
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
    rw [FrameMove.gs_spMap, FrameMove.gs_spMap, ← e, map_mul, gs_mul (𝟙 _) y ⊤ trivial]
    exact congrArg (· * _) (gs_eq (𝟙 _) y ⊤ trivial _).symm
end GlobalTheory.ThetaExtend
