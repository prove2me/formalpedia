-- Prove2me | solution 1 for GlobalTheory.LevActs.exists_lift_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:12:19.458605+00:00
-- url     : https://prove2.me/submissions/643d673b-206d-4f32-8105-375663ef96ce

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelAutActsOnRaisedModel
import Theorems.hex_f9.hex_bb.Thm_P2M_GlobalTheory_LevActs_spMap_id__aabab4003479
import Theorems.hex_2d.hex_dd.Thm_GlobalTheory_Models_Cpt_Above_exists_lift
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.LevActs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {U U' : Scheme.{0}} {F F' : Type} [Field F] [Field F'] {c : U ⟶ Sp F} {c' : U' ⟶ Sp F'} {t₀ : SAB H U}
  {t₀' : SAB H U'} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* F} {β' : O' →+* F'}
namespace GlobalTheory.LevActs
theorem _root_.solution {C' : Cpt c' t₀' β'} {C : Cpt c t₀ β} {b : O →+* O'} {r : U' ⟶ U} {ν : SABMap t₀' t₀ r}
    (a : C'.Above C b r ν) (hD : IsDedFrac β') (e' : U' ⟶ U') (n' : SABMap t₀' t₀' e') (ρ : C.X ⟶ C.X)
    (mu : SABMap C.t C.t ρ) (he' : e' ≫ c' = c') (hρ : ρ ≫ C.s = C.s) (hj : r ≫ C.j ≫ ρ = e' ≫ r ≫ C.j)
    (hφ : ν.φ ≫ C.m.φ ≫ mu.φ = n'.φ ≫ ν.φ ≫ C.m.φ) :
    ∃ (h : C'.X ⟶ C'.X) (mu' : SABMap C'.t C'.t h), h ≫ C'.s = C'.s ∧ C'.j ≫ h = e' ≫ C'.j ∧
      C'.m.φ ≫ mu'.φ = n'.φ ≫ C'.m.φ := by
  obtain ⟨m, hm⟩ := ObjMaps.exists_sab_comp mu a.mu
  obtain ⟨h, mu', hh, -, -, h₁, h₂, -⟩ := Cpt.Above.exists_lift E H U F O c t₀ β U' F' O' c' t₀' β' U' F' O' c' t₀' β'
    C C' C' b (RingHom.id _) (RingHom.id _) r ν a e' n' (a.π ≫ ρ) m
    (by rw [Category.assoc, hρ, a.π_over, RingHom.id_comp]) hD (by rw [RingHom.id_comp, RingHom.comp_id])
    (by rw [he', spMap_id', Category.comp_id]) (by rw [← Category.assoc, a.j_comm, Category.assoc, hj])
    (by rw [hm, ← Category.assoc, a.φ_comm, Category.assoc, hφ])
  exact ⟨h, mu', by rw [hh, spMap_id', Category.comp_id], h₁, h₂⟩
end GlobalTheory.LevActs
