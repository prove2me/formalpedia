-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.fourth_statement_of_previous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:04:31.529879+00:00
-- url     : https://prove2.me/submissions/9fe9bedd-c98f-4d0f-a919-d1ea3f0f0efe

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
import Theorems.hex_f6.hex_69.Thm_Formalism_MainNotions_KappaEndpoints_chk_big
import Theorems.hex_f2.hex_24.Thm_Formalism_MainNotions_KappaEndpoints_fourth_statement_of_loops_alt
import Theorems.hex_77.hex_50.Thm_Formalism_MainNotions_sc_one_lt_L
import Theorems.hex_e6.hex_6a.Thm_Formalism_MainNotions_two_le_fR
import Theorems.hex_1f.hex_da.Thm_Formalism_MainNotions_two_le_mR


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
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Aa C CX c A : ℝ)
    (hCl : 2 < Cl) (hClC : C ^ 2 ≤ Cl) (hC' : 1 ≤ C') (hcC' : c ≤ C') (hA : 1 ≤ Aa)
    (hC : 0 ≤ C) (hCA : 3 * C ≤ A) (hCX : 0 ≤ CX) (hCXA : CX ≤ A) (hA40 : 40 ≤ A) (hc0 : 0 ≤ c)
    (h1 : ∀ u, VanishingOnXAndXPlusMass.Conclusion4 D large₂ u u C' Cl Cg cb Cu cT CT C0 Aa C)
    (hX : ∀ u, VanishingOnXAndXPlusMass.Conclusion1 D large₂ u u C' Cl Cg cb Cu cT CT C0 Aa CX c)
    (hM : ∀ u, chk_MassSum D u)
    (hone : LatticeIndexAndWeightTheory.Hyp D large₂ C' Cl Cg cb Cu cT CT C0 → ∀ u, chk_SCone D large₂ u A) :
    LatticeIndexAndWeightTheory.Conclusion4 D large₂ C' Cl Cg cb Cu cT CT C0 A := by
  intro hH
  have hS := hH.1.1
  obtain ⟨-, a2, -, -, -, -, a7, -, -, -, -, -, -, -, -, -, -, -, a19, -⟩ := hS
  have hL : 1 < large₂.sc.L := sc_one_lt_L large₂
  have hm := two_le_mR D
  have hf := two_le_fR D
  have hk5 : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  have hk0 : (0 : ℝ) < D.R.k := by exact_mod_cast (by omega : 0 < D.R.k)
  have hkC : C' ≤ D.R.k := by
    have h1 : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := by
      have : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 5 := one_le_pow₀ (by linarith)
      nlinarith [mul_le_mul this (by linarith : (1 : ℝ) ≤ D.R.f) zero_le_one (by positivity)]
    calc C' = C' * 1 := by ring
      _ ≤ C' * ((D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = C' * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := by ring
      _ ≤ D.R.k := a2
  have hkv : 0 < (D.R.k : ℝ) * D.host.v := mul_pos hk0 (by linarith)
  have hc : c ≤ D.R.k * D.host.v := by nlinarith
  have hbig : C * D.R.k * large₂.sc.b ^ (C ^ 2 * (D.R.m : ℝ) ^ 2) ≤ A ^ (D.R.k - 1) :=
    chk_big C A Cl large₂.sc.L D.R.m D.R.k hC (by linarith) hA40 hClC (by linarith) a7 hk5
  exact fourth_statement_of_loops_alt D large₂ C' Cl Cg cb Cu cT CT C0 Aa C CX c A hCl hC' hA h1 hX hC hCA hCX hCXA hc0 hc hkv hbig hM hone hH
end Formalism.MainNotions.KappaEndpoints
