-- Prove2me | solution 1 for Formalism.L2.DIV.Arith4S.mul_rpow_le_exp_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T20:37:36.178629+00:00
-- url     : https://prove2.me/submissions/c6f4e0c2-8d67-481d-8220-bc7333d3f61f

import Mathlib
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_90.Def_Formalism_LocalToGlobal_Divisibility_TwistedPlaceEtaSumLeExtended
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
import Theorems.hex_9a.hex_f5.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_h6
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_64.hex_91.Thm_GZeroLogBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open NumberField IsDedekindDomain
open Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
namespace Formalism.L2.DIV.Arith4S
theorem _root_.solution {x eps c e : ℝ} (hx1 : 1 ≤ x) (heps : 0 < eps) (he : 0 ≤ e)
    (hxc : c * (Nat.factorial ⌈(e + 1) / eps⌉₊ : ℝ) ≤ x) : c * x ^ e ≤ Real.exp (x ^ eps) := by
  set N := ⌈(e + 1) / eps⌉₊ with hNdef
  have hx0 : 0 < x := by linarith
  have hN : e + 1 ≤ eps * (N : ℝ) := by
    have := Nat.le_ceil ((e + 1) / eps)
    rw [← hNdef, div_le_iff₀ heps] at this
    linarith
  have hF : (0 : ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hxe : 0 ≤ x ^ e := Real.rpow_nonneg hx0.le _
  have h1 : (x ^ eps) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (x ^ eps) :=
    Real.pow_div_factorial_le_exp _ (Real.rpow_nonneg hx0.le _) N
  have h2 : (x ^ eps) ^ N = x ^ (eps * (N : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  have h3 : x ^ (e + 1) ≤ x ^ (eps * (N : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 hN
  have h4 : x ^ (e + 1) = x * x ^ e := by rw [Real.rpow_add hx0, Real.rpow_one, mul_comm]
  by_cases hc : c ≤ 0
  · have : c * x ^ e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hxe
    linarith [Real.exp_pos (x ^ eps)]
  · replace hc : 0 < c := lt_of_not_ge hc
    have h5 : c * x ^ e * (Nat.factorial N : ℝ) ≤ x * x ^ e := by
      have := mul_le_mul_of_nonneg_right hxc hxe
      nlinarith
    have h6 : c * x ^ e ≤ x ^ (e + 1) / (Nat.factorial N : ℝ) := by
      rw [le_div_iff₀ hF, h4]; exact h5
    calc c * x ^ e ≤ x ^ (e + 1) / (Nat.factorial N : ℝ) := h6
      _ ≤ x ^ (eps * (N : ℝ)) / (Nat.factorial N : ℝ) := div_le_div_of_nonneg_right h3 hF.le
      _ = (x ^ eps) ^ N / (Nat.factorial N : ℝ) := by rw [h2]
      _ ≤ Real.exp (x ^ eps) := h1
end Formalism.L2.DIV.Arith4S
