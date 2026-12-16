-- Prove2me | solution 1 for GlobalTheory.LabelTransfer.isAlgebraic_padicAlgCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:23.445416+00:00
-- url     : https://prove2.me/submissions/4b071c0e-0e4b-4a38-bec7-33bd33de9526

import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenMap
import Definitions.hex_62.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuationSubring
import Definitions.hex_74.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedPsiCoordinatesOfTauUnits
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_34.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointsAlgClosureFractionRingBijective
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_8d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicMemRangeCompleteDvrPadicAlgCl
import Definitions.hex_b1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelCongruenceEndoAllAlgClosedFields
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_76.hex_02.Thm_GlobalTheory_PadicUnitBall_padic_mem_range
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Poinc.FibLat GlobalTheory.Poinc.Eq8
open GlobalTheory GlobalTheory.LabelTransfer
namespace GlobalTheory.LabelTransfer
theorem _root_.solution (p : ℕ) [Fact p.Prime] (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [CharZero V] (hc : IsAdicComplete (IsLocalRing.maximalIdeal V) V)
    [Algebra (FractionRing V) (PadicAlgCl p)]
    (hV : ∀ x : FractionRing V, ‖algebraMap _ (PadicAlgCl p) x‖ ≤ 1 ↔
      x ∈ Set.range (algebraMap V (FractionRing V))) :
    Algebra.IsAlgebraic (FractionRing V) (PadicAlgCl p) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨P, hP0, hPz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) z
  set κ := algebraMap (FractionRing V) (PadicAlgCl p)
  have hl : P.map (algebraMap ℚ_[p] (PadicAlgCl p)) ∈ Polynomial.lifts κ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact GlobalTheory.PadicUnitBall.padic_mem_range p V hc κ hV _
  obtain ⟨P', hP'⟩ := hl
  rw [Polynomial.coe_mapRingHom] at hP'
  refine ⟨P', fun h => hP0 ?_, ?_⟩
  · have : P.map (algebraMap ℚ_[p] (PadicAlgCl p)) = 0 := by rw [← hP', h, Polynomial.map_zero]
    exact (Polynomial.map_eq_zero_iff (algebraMap ℚ_[p] (PadicAlgCl p)).injective).1 this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change Polynomial.eval z (P'.map κ) = 0
    rw [hP', ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, hPz]
end GlobalTheory.LabelTransfer
