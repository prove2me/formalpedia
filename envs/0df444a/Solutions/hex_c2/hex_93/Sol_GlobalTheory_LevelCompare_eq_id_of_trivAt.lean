-- Prove2me | solution 1 for GlobalTheory.LevelCompare.eq_id_of_trivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:34.393816+00:00
-- url     : https://prove2.me/submissions/6a5318d6-b655-4eac-9698-e5a28fec3552

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_86.hex_8c.Thm_GlobalTheory_LevelCompare_Matches_unique
import Theorems.hex_98.hex_61.Thm_GlobalTheory_LevelCompare_IsSimil_unique
import Theorems.hex_99.hex_5b.Thm_GlobalTheory_LevelCompare_isReduced
import Theorems.hex_6f.hex_ae.Thm_GlobalTheory_ObjMaps_id_comp_cancel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {l l₂ : Level H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution (Xo : Moduli D l) {u : Lhat D ≃ₗ[Zhat] Lhat D} (hu : u ∈ trivAt D l) {r : Xo.X ⟶ Xo.X}
    (hr : r ≫ Xo.s = Xo.s) (h : ChangesLevelBy Xo u r) : r = 𝟙 _ := by
  obtain ⟨m, h₁, h₂⟩ := h
  obtain ⟨i, -⟩ := (ObjMaps.id_comp_cancel E H D l _ _ _ _ _ _ _ _ _ _ _ _ Xo.univ Xo.univ Xo.univ).1
  exact (Xo.rep Xo.X Xo.s (isReduced Xo) Xo.univ).unique
    ⟨hr, ⟨⟨m, fun a => h₁ a a (hu.1 _), fun a => h₂ a a (hu.2 _)⟩⟩⟩ ⟨Category.id_comp _, ⟨i⟩⟩
end GlobalTheory.LevelCompare
