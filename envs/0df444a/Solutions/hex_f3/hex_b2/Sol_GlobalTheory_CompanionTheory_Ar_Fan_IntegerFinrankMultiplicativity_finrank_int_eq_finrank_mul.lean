-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity.finrank_int_eq_finrank_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:13:15.631843+00:00
-- url     : https://prove2.me/submissions/fa0211ca-ef94-42d5-bd12-05a25f69941e

import Mathlib
import Definitions.hex_cb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanCarrierDimensionBounded
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_82.hex_77.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierDimensionLabelBounded
import Theorems.hex_c1.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Fan_IntegerFinrankMultiplicativity_finrank_int_eq_fraction_mul
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective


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
namespace GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Module.Finite ℤ O]
    (X : Type) [AddCommGroup X] [Module O X] :
    Module.finrank ℤ X = Module.finrank ℤ O * Module.finrank O X := by
  have : CharZero (FractionRing O) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective O (FractionRing O))
  have h := finrank_int_eq_fraction_mul O (FractionRing O) O
  rw [Module.finrank_self, mul_one] at h
  rw [finrank_int_eq_fraction_mul O (FractionRing O) X, h]
end GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity
