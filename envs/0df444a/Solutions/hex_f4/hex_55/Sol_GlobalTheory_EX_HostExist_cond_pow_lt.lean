-- Prove2me | solution 1 for GlobalTheory.EX.HostExist.cond_pow_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:06.75652+00:00
-- url     : https://prove2.me/submissions/38ec11fd-e3c6-4622-b973-d5843b68eb60

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_31.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsThinPrimeSetStatement
import Definitions.hex_d2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTwoLargeNormOnePrimesStatement
import Definitions.hex_73.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimesInProgressionBoundedStatement
import Definitions.hex_a8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElementsStatement
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_67.hex_22.Def_Development_AutomorphicArithmetic_EvenBoxes_BoxBoundForHost
import Definitions.hex_3d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostExistenceOfChoices
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_97.hex_06.Thm_GlobalTheory_scale_poly_comparison


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.HostExist
namespace GlobalTheory.EX.HostExist
theorem _root_.solution (eps C : ℝ) (he : 0 < eps) (hC : 1 ≤ C) : ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks) (q d : ℕ),
    s.eps = eps → x0 ≤ s.x → Rowq s.x s.eps R.n q d →
      (4 * (R.n : ℝ) * q * d) ^ C < ((R.k : ℝ) * s.b) ^ 8 := by
  obtain ⟨x2, h2⟩ := GlobalTheory.scale_poly_comparison eps (2 * C) 1 he one_pos
  refine ⟨x2, fun s R q d hs hx hrow => ?_⟩
  obtain ⟨-, -, h3, -, -, -, h7⟩ := h2 s hs hx
  rw [Real.rpow_one] at h3 h7
  have hxc : 1 ≤ s.x ^ (2 * C) := Real.one_le_rpow s.one_lt_alt.le (by linarith)
  have hn : (0 : ℝ) < R.n := by exact_mod_cast R.ord_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast hrow.1.pos
  have hd : (0 : ℝ) < d := by exact_mod_cast hrow.2.2.2.2.1.pos
  have hN : (0 : ℝ) < 4 * (R.n : ℝ) * q * d := by positivity
  have hlog := hrow.2.2.2.2.2.2.2.2.2.2
  have a1 : (4 * (R.n : ℝ) * q * d) ^ C ≤ Real.exp (2 * C * s.x ^ (s.eps / 5) * Real.log s.x ^ 2) := by
    rw [Real.rpow_def_of_pos hN]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hX : 0 < s.X' := Real.exp_pos _
  have a2 : Real.exp (2 * C * s.x ^ (s.eps / 5) * Real.log s.x ^ 2) ≤ s.X' :=
    (le_mul_of_one_le_right (Real.exp_pos _).le hxc).trans h7
  have a3 : s.X' ≤ s.b := (le_mul_of_one_le_left hX.le hxc).trans h3
  have hb : 1 < s.b := by
    have : 0 < s.L := Real.rpow_pos_of_pos (by have := s.one_lt_alt; linarith) _
    exact Real.one_lt_exp_iff.2 this
  have hk : (1 : ℝ) ≤ R.k := by
    have := R.m_add_three_le_k
    exact_mod_cast (by omega : 1 ≤ R.k)
  have a4 : s.b ≤ R.k * s.b := le_mul_of_one_le_left (by linarith) hk
  have a5 : (R.k : ℝ) * s.b < ((R.k : ℝ) * s.b) ^ 8 := lt_self_pow₀ (by linarith) (by norm_num)
  linarith
end GlobalTheory.EX.HostExist
