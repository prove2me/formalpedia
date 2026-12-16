-- Prove2me | Theorems.hex_0e.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Fan_QuotientCell_projective_quot_orad
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.QuotientCell.projective_quot_orad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:07:19.679068+00:00
-- url     : https://prove2.me/theorems/0ed7779d-5365-51cb-b5b9-9ae95effb255
-- title:
--   Quotient Cell: projective quot orad
-- statement:
--   The Quotient Cell construction uses the projective quot orad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CellOfQuotientCell.lean#L13-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CellOfQuotientCell.lean#L13-L41

import Mathlib
import Definitions.hex_07.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellOfQuotientCellRadicalPullback
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_ee.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellOfQuotientCell
import Theorems.hex_72.hex_ba.Thm_GlobalTheory_PolFan_CarDim_projective_quot_orad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim GlobalTheory.CompanionTheory.Ar.Fan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.QuotientCell

theorem GlobalTheory.CompanionTheory.Ar.Fan.QuotientCell.projective_quot_orad (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (X : Type)
    [AddCommGroup X] [Module O X] [Module.Finite O X] (β : LinearMap.BilinForm ℤ X) :
    Module.Projective O (X ⧸ (orad β : Submodule O X)) := by sorry
