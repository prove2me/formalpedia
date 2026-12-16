-- Prove2me | solution 1 for GlobalTheory.T.multiple_cells_among_polyhedral_fan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:04:04.128973+00:00
-- url     : https://prove2.me/submissions/520a2947-ed15-49a6-884a-73f375e18ead

import Mathlib
import Definitions.hex_a3.hex_78.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MultipleCellsAmongPolyhedralFan
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_20.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MultipleCellsAmongPolyhedralFanStatement
import Theorems.hex_e2.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Fan_MultipleCells_multCellsAmong_of_isPolyFan
import Theorems.hex_11.hex_5a.Thm_GlobalTheory_PolFan_CellClass_multCellsAmong_of_isPolyFan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (φ : InvFun O),
    IsPolyFan bar q φ → ∀ M : ℕ, ∃ n : ℕ, MultCellsAmong bar q φ M n := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.MultipleCells.multCellsAmong_of_isPolyFan | exact GlobalTheory.CompanionTheory.Ar.Fan.MultipleCells.multCellsAmong_of_isPolyFan | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.MultipleCells.multCellsAmong_of_isPolyFan <;> assumption)
end _root_.GlobalTheory.T
