-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.Br.smallCosts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:09:53.892316+00:00
-- url     : https://prove2.me/submissions/268dc400-4c9c-45dd-b390-b27924b3cba0

import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_CostPropositionBasicBound
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_cb.hex_d1.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_rle
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
variable (D : D7) (s : Scale)
namespace Formalism.MainNotions.ZetaZeroFreeRegion.Br
theorem _root_.solution (c Cd CL η : ℝ) (hS : SizesAt D s (s.eps / 4)) (hη0 : 0 < η)
    (hη : Real.log η ≤ s.x ^ (s.eps / 4)) (hL : LargeX s.x s.eps c Cd CL) :
    ThickSetMeanBounds.SmallCosts s.x s.eps (D.R.f : ℝ) s.b η (Real.exp (-(c * s.x ^ (s.eps / 8)))) Cd CL := by
  obtain ⟨h3, hmv, he1, he2, h2, -⟩ := hL
  obtain ⟨-, hn2, -⟩ := hS
  have hx1 : 1 ≤ s.x := by linarith
  have hx0 : 0 < s.x := by linarith
  have hε := s.eps_pos
  have hε2 := s.eps_lt
  have hn3 : (D.R.n : ℝ) ≤ s.x ^ 3 := by
    refine hn2.trans ?_
    rw [← Real.rpow_natCast]
    exact rle hx1 (by push_cast; nlinarith)
  have hf : (D.R.f : ℝ) = 2 * D.R.n := by unfold Ranks.f; push_cast; ring
  have hn0 : (0 : ℝ) ≤ D.R.n := Nat.cast_nonneg _
  have hfx : (D.R.f : ℝ) * (s.x + 1) ≤ 4 * s.x ^ 4 := by
    rw [hf]
    have : (D.R.n : ℝ) * (s.x + 1) ≤ s.x ^ 3 * (2 * s.x) :=
      mul_le_mul hn3 (by linarith) (by linarith) (by positivity)
    nlinarith
  have hfx0 : 0 ≤ (D.R.f : ℝ) * (s.x + 1) := by rw [hf]; positivity
  refine ⟨hmv, ?_, ?_⟩
  · rw [Real.exp_neg, le_div_iff₀ hx0]
    have hE : 0 < Real.exp (c * s.x ^ (s.eps / 8)) := Real.exp_pos _
    have : 2 * (D.R.f : ℝ) * (s.x + 1) * (Real.exp (c * s.x ^ (s.eps / 8)))⁻¹ * s.x =
        (2 * ((D.R.f : ℝ) * (s.x + 1)) * s.x) / Real.exp (c * s.x ^ (s.eps / 8)) := by
      field_simp
    rw [this, div_le_one hE]
    calc 2 * ((D.R.f : ℝ) * (s.x + 1)) * s.x ≤ 2 * (4 * s.x ^ 4) * s.x := by
          apply mul_le_mul_of_nonneg_right _ hx0.le; linarith
      _ = 8 * s.x ^ 5 := by ring
      _ ≤ _ := he1
  · rw [le_div_iff₀ hx0]
    set E4 := Real.exp (1 * s.x ^ (s.eps / 4)) with hE4
    have hE41 : 1 ≤ E4 := Real.one_le_exp (by rw [one_mul]; exact Real.rpow_nonneg hx0.le _)
    have hηE : η ≤ E4 := by
      rw [← Real.exp_log hη0, hE4, one_mul]; exact Real.exp_le_exp.2 hη
    have hbb : E4 * E4 ≤ s.b := by
      rw [hE4, ← Real.exp_add]
      unfold Scale.b Scale.L
      apply Real.exp_le_exp.2
      have e : s.x ^ s.eps = s.x ^ (s.eps / 4) * s.x ^ (3 * s.eps / 4) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      rw [e]
      nlinarith [Real.rpow_nonneg hx0.le (s.eps / 4)]
    calc 6 * (D.R.f : ℝ) * (s.x + 1) * (η + 1) * s.x
        = 6 * ((D.R.f : ℝ) * (s.x + 1)) * (η + 1) * s.x := by ring
      _ ≤ 6 * (4 * s.x ^ 4) * (2 * E4) * s.x := by
          apply mul_le_mul_of_nonneg_right _ hx0.le
          apply mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = (48 * s.x ^ 5) * E4 := by ring
      _ ≤ E4 * E4 := mul_le_mul_of_nonneg_right he2 (by linarith)
      _ ≤ s.b := hbb
end Formalism.MainNotions.ZetaZeroFreeRegion.Br
