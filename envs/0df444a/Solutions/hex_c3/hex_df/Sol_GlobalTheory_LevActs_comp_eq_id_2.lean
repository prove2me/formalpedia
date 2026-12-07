-- Prove2me | solution 2 for GlobalTheory.LevActs.comp_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:41:05.530995+00:00
-- url     : https://prove2.me/submissions/85e98e7f-e18f-4383-9f07-863d1a99f959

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
import Theorems.hex_b7.hex_09.Thm_GlobalTheory_LevActs_eta_congr
import Theorems.hex_b3.hex_46.Thm_GlobalTheory_LevActs_map_unique
import Theorems.hex_84.hex_76.Thm_GlobalTheory_LevActs_isReduced_X
import Theorems.hex_0e.hex_5e.Thm_GlobalTheory_LevelFibre_mem_of_modN
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_ObjMaps_exists_sab_id
import Theorems.hex_a6.hex_0d.Thm_GlobalTheory_SimMb_mem_of_modN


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
variable {D : Datum H}
namespace GlobalTheory.LevActs
theorem _root_.solution (hL : Out.Laws) {l : Level H} (hA : l.A = 1) (Xo : Moduli D l) {g g' : D.La → D.La}
    {f f' : Xo.X ⟶ Xo.X} (ν : SABMap Xo.univ.t Xo.univ.t f) (ν' : SABMap Xo.univ.t Xo.univ.t f')
    (hf : f ≫ Xo.s = Xo.s) (hf' : f' ≫ Xo.s = Xo.s)
    (h : ∀ a, (Xo.univ.eta (g a)).left ≫ ν.φ = f ≫ (Xo.univ.eta a).left)
    (h' : ∀ a, (Xo.univ.eta (g' a)).left ≫ ν'.φ = f' ≫ (Xo.univ.eta a).left)
    (hg : ∀ a, D.ModN l.M (g (g' a) - a)) : f ≫ f' = 𝟙 _ := by
  obtain ⟨n, hn⟩ := ObjMaps.exists_sab_comp ν' ν
  obtain ⟨i, hi⟩ := ObjMaps.exists_sab_id Xo.univ.t
  refine (map_unique hL hA Xo (isReduced_X Xo) n i (by rw [Category.assoc, hf', hf, Category.id_comp])
    fun a => ⟨Xo.univ.eta a, ?_, by rw [hi, Category.comp_id, Category.id_comp]⟩).1
  conv_lhs => rw [← eta_congr _ (SimMb.mem_of_modN D l (hg a))]
  rw [hn, ← Category.assoc, h, Category.assoc, h', Category.assoc]
end GlobalTheory.LevActs
