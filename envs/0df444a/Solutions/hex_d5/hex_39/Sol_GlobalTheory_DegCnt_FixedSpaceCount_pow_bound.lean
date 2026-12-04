-- Prove2me | solution 1 for GlobalTheory.DegCnt.FixedSpaceCount.pow_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:19:23.632239+00:00
-- url     : https://prove2.me/submissions/3c0745a1-f11e-4243-b58a-57c09ab48849

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBound
import Definitions.hex_6d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardEmbeddedDataWithGivenFixedLatticeStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedLatticeInfEqAndPairingOfIsometryStatement
import Definitions.hex_ce.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedDataStatement
import Definitions.hex_71.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIsometriesFixingSubspaceDefiniteLatticesLeStatement
import Definitions.hex_d2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesIndexFixedTraceLeStatement
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountIsometryPairsWithGivenFixedSpace
import Theorems.hex_d1.hex_ac.Thm_GlobalTheory_DegCnt_DatCount_GenBy_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_05.hex_81.Thm_GlobalTheory_Mass_LocWitt_Rel_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FixedSpaceCount
namespace GlobalTheory.DegCnt.FixedSpaceCount
theorem _root_.solution (A c : ℝ) (n y x x' u k : ℕ) (hn : 1 ≤ n) (hy : 1 ≤ y) (hx : y ≤ x) (hx' : 1 ≤ x')
    (hu : u ≤ k) (hc : 0 ≤ c) (hA : (n : ℝ) * (y : ℝ) ^ 2 ≤ A) :
    (y : ℝ) ^ ((u : ℝ) + c) ≤ (A / n) ^ ((k : ℝ) / 2) * ((x : ℝ) * x') ^ c := by
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx1 : (y : ℝ) ≤ x := by exact_mod_cast hx
  have hx2 : (1 : ℝ) ≤ x' := by exact_mod_cast hx'
  rw [Real.rpow_add (by linarith)]
  have h1 : (y : ℝ) ^ (u : ℝ) ≤ (A / n) ^ ((k : ℝ) / 2) := by
    calc (y : ℝ) ^ (u : ℝ) ≤ (y : ℝ) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hy1 (by exact_mod_cast hu)
      _ = ((y : ℝ) ^ 2) ^ ((k : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1
          push_cast
          ring
      _ ≤ (A / n) ^ ((k : ℝ) / 2) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          rw [le_div_iff₀ hn1]
          linarith
  have h2 : (y : ℝ) ^ c ≤ ((x : ℝ) * x') ^ c :=
    Real.rpow_le_rpow (by linarith) (by nlinarith) hc
  exact mul_le_mul h1 h2 (by positivity) ((by positivity : (0 : ℝ) ≤ (y : ℝ) ^ (u : ℝ)).trans h1)
end GlobalTheory.DegCnt.FixedSpaceCount
