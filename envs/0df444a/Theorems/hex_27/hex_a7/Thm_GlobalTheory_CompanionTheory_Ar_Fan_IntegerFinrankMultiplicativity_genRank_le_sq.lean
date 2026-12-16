-- Prove2me | Theorems.hex_27.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Fan_IntegerFinrankMultiplicativity_genRank_le_sq
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity.genRank_le_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:42:22.113047+00:00
-- url     : https://prove2.me/theorems/27a7292e-9ae7-501b-a003-493a509d5f15
-- title:
--   Integer Finrank Multiplicativity: gen Rank le sq
-- statement:
--   The Integer Finrank Multiplicativity construction uses the gen Rank le sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierDimensionLabelBounded.lean#L132-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierDimensionLabelBounded.lean#L132-L151

import Mathlib
import Definitions.hex_cb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanCarrierDimensionBounded
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_82.hex_77.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierDimensionLabelBounded
import Theorems.hex_ca.hex_3b.Thm_GlobalTheory_PolFan_genRank_le_sq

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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity

theorem GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity.genRank_le_sq (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Module.Finite ℤ O] (q : ℕ)
    (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X]
    (hX : Module.finrank O X ≤ q) {m : ℕ} (γ : Fin m → LinearMap.BilinForm ℤ X) :
    genRank γ ≤ (q * Module.finrank ℤ O) ^ 2 := by sorry
