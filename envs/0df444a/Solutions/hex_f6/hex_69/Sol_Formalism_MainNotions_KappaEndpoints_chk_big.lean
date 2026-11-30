-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.chk_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:51:10.050651+00:00
-- url     : https://prove2.me/submissions/b50fc04a-376e-45a1-b5ca-66585a67e2ac

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_40.hex_f0.Thm_Formalism_MainNotions_KappaEndpoints_chk_kexp
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (C A Cl L : ℝ) (m k : ℕ) (hC : 0 ≤ C) (hCA : C ≤ A) (hA : 40 ≤ A) (hCl : C ^ 2 ≤ Cl) (hL : 0 ≤ L)
    (hk : Cl * ((m : ℝ) ^ 2 * L) ≤ k) (hk5 : 5 ≤ k) :
    C * k * Real.exp L ^ (C ^ 2 * (m : ℝ) ^ 2) ≤ A ^ (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 5 := ⟨k - 5, by omega⟩
  have e1 : Real.exp L ^ (C ^ 2 * (m : ℝ) ^ 2) = Real.exp (L * (C ^ 2 * (m : ℝ) ^ 2)) := (Real.exp_mul _ _).symm
  have e2 : L * (C ^ 2 * (m : ℝ) ^ 2) ≤ ((n + 5 : ℕ) : ℝ) := by
    have : C ^ 2 * ((m : ℝ) ^ 2 * L) ≤ Cl * ((m : ℝ) ^ 2 * L) := mul_le_mul_of_nonneg_right hCl (by positivity)
    calc L * (C ^ 2 * (m : ℝ) ^ 2) = C ^ 2 * ((m : ℝ) ^ 2 * L) := by ring
      _ ≤ _ := le_trans this hk
  have e3 : Real.exp (L * (C ^ 2 * (m : ℝ) ^ 2)) ≤ Real.exp ((n : ℝ) + 5) := by
    refine Real.exp_le_exp.2 (le_trans e2 (le_of_eq ?_)); push_cast; ring
  have e4 : (40 : ℝ) ^ (n + 3) ≤ A ^ (n + 3) := pow_le_pow_left₀ (by norm_num) hA _
  have hA0 : 0 ≤ A := by linarith
  rw [e1, show n + 5 - 1 = (n + 3) + 1 from by omega, pow_succ]
  have hk' : ((n + 5 : ℕ) : ℝ) = (n : ℝ) + 5 := by push_cast; ring
  rw [hk']
  calc C * ((n : ℝ) + 5) * Real.exp (L * (C ^ 2 * (m : ℝ) ^ 2))
      ≤ C * ((n : ℝ) + 5) * Real.exp ((n : ℝ) + 5) := mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = (((n : ℝ) + 5) * Real.exp ((n : ℝ) + 5)) * C := by ring
    _ ≤ A ^ (n + 3) * A := mul_le_mul (le_trans (chk_kexp n) e4) hCA hC (by positivity)
end Formalism.MainNotions.KappaEndpoints
