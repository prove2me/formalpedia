-- Prove2me | Theorems.hex_12.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarSubdivisionDropsCells_exists_star_drop_multCells
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivisionDropsCells.exists_star_drop_multCells
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:16:24.11872+00:00
-- url     : https://prove2.me/theorems/12fe58dc-c4ba-55fc-975c-c607ab84a9b3
-- title:
--   Star Subdivision Drops Cells: exists star drop mult Cells
-- statement:
--   The Star Subdivision Drops Cells construction uses the exists star drop mult Cells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StarSubdivisionDropsMultCells.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StarSubdivisionDropsMultCells.lean#L15-L35

import Mathlib
import Definitions.hex_0d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionRemovesMaxMultiplicityCells
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_aa.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsStarSubdivisionStatement
import Definitions.hex_c3.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsTwistedCentreSetStatement
import Definitions.hex_2c.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsTwistedSimplicialStarLabelStatement
import Definitions.hex_ff.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarSubdivisionMultLeStatement
import Definitions.hex_59.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarSubdivisionDropsMultCells
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_PolFan_exists_star_drop_multCells
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivisionDropsCells

theorem GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivisionDropsCells.exists_star_drop_multCells : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (φ lab : InvFun O),
    (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) →
    IsPolyFan bar q φ → IsTwG w0 φ → IsTwG w0 lab → SimpLab bar q φ lab → ∀ M n : ℕ, 2 ≤ M →
    maxMult bar q φ ≤ M → MultCellsAmong bar q φ M (n + 1) →
    ∃ φ' lab' : InvFun O, IsPolyFan bar q φ' ∧ IsTwG w0 φ' ∧ IsTwG w0 lab' ∧ SimpLab bar q φ' lab' ∧
      Subordinate bar q φ' φ ∧ maxMult bar q φ' ≤ M ∧ MultCellsAmong bar q φ' M n := by sorry
