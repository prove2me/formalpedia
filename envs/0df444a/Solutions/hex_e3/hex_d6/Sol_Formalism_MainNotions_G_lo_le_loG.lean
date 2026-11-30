-- Prove2me | solution 1 for Formalism.MainNotions.G.lo_le_loG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:27:41.990827+00:00
-- url     : https://prove2.me/submissions/9219ea34-1838-4380-b3bc-23df9923fe25

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Theorems.hex_f4.hex_e9.Thm_Formalism_MainNotions_G_sc_x_pos
import Theorems.hex_b7.hex_5f.Thm_Formalism_MainNotions_G_sc_one_lt_a
import Theorems.hex_58.hex_96.Thm_P2M_Formalism_MainNotions_G_sc_b__nonneg_1f0ad5d42c33
import Theorems.hex_e1.hex_de.Thm_P2M_Formalism_MainNotions_G_sc_w___nonneg_1c150f32c277
import Theorems.hex_eb.hex_28.Thm_Formalism_MainNotions_G_sc_delta1_pos
import Theorems.hex_76.hex_b2.Thm_Formalism_MainNotions_G_rG_eq
import Theorems.hex_bb.hex_fe.Thm_Formalism_MainNotions_G_exponent_ge_least_exponent
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G
theorem _root_.solution (K : Consts) (L : SizeData₂ D) (hK : 0 ≤ K.La) (hLa : La K L.sc = L.LaG) (C bo : ℝ) (p : ℕ)
    (hp : p.Prime) : lo K L C bo p ≤ loG L (4 * |C| + 1) bo p := by
  have hx := sc_x_pos L.sc
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := lt_trans one_pos hp1
  have habs := abs_nonneg C
  have hle := le_abs_self C
  set C' : ℝ := 4 * |C| + 1 with hC'
  have hCC' : C ≤ C' := by linarith
  have hC'1 : 1 ≤ C' := by linarith
  have hC'0 : 0 ≤ C' := by linarith
  have ha := sc_one_lt_a L.sc
  have hlg : 0 ≤ Real.logb p (2 * L.sc.a) := Real.logb_nonneg hp1 (by linarith)
  have hlx : 0 ≤ Real.log L.sc.x := Real.log_nonneg L.sc.one_lt_alt.le
  have hb' := sc_b'_nonneg L.sc
  have hw := sc_w''_nonneg L.sc D.R.n
  have hd := sc_delta1_pos L.sc
  have hSc := L.Sc_pos
  have hη := L.etaSz_pos
  have hk : (0 : ℝ) ≤ (D.R.k : ℝ) := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (D.R.t : ℝ) := Nat.cast_nonneg _
  have hLaG : 0 ≤ L.LaG := by
    rw [← hLa]
    unfold La
    exact mul_nonneg (mul_nonneg hK (by positivity)) (Real.log_nonneg ha.le)

  have hcp : C * (cG L + L.etaSz) * Real.logb p (2 * L.sc.a) ≤
      C' * (L.Sc + D.R.k + L.etaSz) * Real.logb p (2 * L.sc.a) := by
    apply mul_le_mul_of_nonneg_right _ hlg
    unfold cG
    have h1 : C * (4 * L.Sc + L.etaSz) ≤ |C| * (4 * L.Sc + L.etaSz) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    have h2 := mul_nonneg habs hη.le
    have h3 := mul_nonneg habs hk
    have h4 := mul_nonneg habs hSc.le
    rw [hC']
    nlinarith

  have hpr : (if IsResidueClassZero D p then
      (if (p : ℝ) < L.sc.p0 D.R.k then C * (rG L.sc : ℝ) * L.sc.b' * Real.log L.sc.x
       else if (p : ℝ) < L.sc.X' then
         L.sc.b' / L.sc.x + L.etaSz + C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 + bo
       else 0) else 0) ≤
      (if D.host.cls p = PrimeClass.inertClass then
      (if (p : ℝ) < L.sc.p0 D.R.k then C' * (Formalism.MainNotions.rG L.sc.eps : ℝ) * L.sc.b' * Real.log L.sc.x
       else if (p : ℝ) < L.sc.X' then
         C' * (L.sc.b' / L.sc.x + L.etaSz + L.Sc + (L.sc.w'' D.R.n + D.R.t) * Real.log L.sc.x / L.sc.delta1) + bo
       else 0) else 0) := by
    by_cases hc : D.host.cls p = PrimeClass.inertClass
    · rw [if_pos hc, if_pos hc]
      by_cases h0 : (p : ℝ) < L.sc.p0 D.R.k
      · rw [if_pos h0, if_pos h0, ← rG_eq]
        have h1 : 0 ≤ (rG L.sc : ℝ) * L.sc.b' * Real.log L.sc.x :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hb') hlx
        nlinarith [mul_nonneg (sub_nonneg.2 hCC') h1]
      · rw [if_neg h0, if_neg h0]
        by_cases h1 : (p : ℝ) < L.sc.X'
        · rw [if_pos h1, if_pos h1]
          have e1 : 0 ≤ L.sc.b' / L.sc.x := div_nonneg hb' hx.le
          have e2 : 0 ≤ L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 := div_nonneg (mul_nonneg hw hlx) hd.le
          have e3 : 0 ≤ (D.R.t : ℝ) * Real.log L.sc.x / L.sc.delta1 := div_nonneg (mul_nonneg ht hlx) hd.le
          have e4 : C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 =
              C * (L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1) := by ring
          have e5 : (L.sc.w'' D.R.n + D.R.t) * Real.log L.sc.x / L.sc.delta1 =
              L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 + (D.R.t : ℝ) * Real.log L.sc.x / L.sc.delta1 := by
            ring
          rw [e4, e5]
          nlinarith [mul_nonneg (sub_nonneg.2 hCC') e2, mul_nonneg (sub_nonneg.2 hC'1) e1,
            mul_nonneg (sub_nonneg.2 hC'1) hη.le, mul_nonneg hC'0 hSc.le, mul_nonneg hC'0 e3]
        · rw [if_neg h1, if_neg h1]
    · rw [if_neg hc, if_neg hc]

  have hor : (if IsResidueClassZero D p ∧ (p : ℝ) < L.sc.X' then
      C * Real.log L.sc.x * (La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) +
        (if (p : ℝ) < L.sc.p0 D.R.k then L.sc.a * (p : ℝ) ^ (-(L1 D L.sc p : ℝ)) else L.sc.a / (p : ℝ) ^ 2))
      else 0) ≤
      (if D.host.cls p = PrimeClass.inertClass ∧ (p : ℝ) < L.sc.X' then
      C' * Real.log L.sc.x * (L.LaG * L.sc.a / ((p : ℝ) * D.R.k) +
        (if (p : ℝ) < L.sc.p0 D.R.k then L.sc.a * (p : ℝ) ^ (-(leastPowerExponent L p : ℝ)) else L.sc.a / (p : ℝ) ^ 2))
      else 0) := by
    by_cases hc : D.host.cls p = PrimeClass.inertClass ∧ (p : ℝ) < L.sc.X'
    · rw [if_pos hc, if_pos hc, hLa]
      have e1 : 0 ≤ L.LaG * L.sc.a / ((p : ℝ) * D.R.k) :=
        div_nonneg (mul_nonneg hLaG (by linarith)) (mul_nonneg hp0.le hk)
      have key : ∀ Z Z' : ℝ, 0 ≤ Z → Z ≤ Z' →
          C * Real.log L.sc.x * (L.LaG * L.sc.a / ((p : ℝ) * D.R.k) + Z) ≤
            C' * Real.log L.sc.x * (L.LaG * L.sc.a / ((p : ℝ) * D.R.k) + Z') := by
        intro Z Z' hZ hZZ
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCC' hlx) (by linarith) (by linarith)
          (mul_nonneg hC'0 hlx)
      by_cases h0 : (p : ℝ) < L.sc.p0 D.R.k
      · rw [if_pos h0, if_pos h0]
        apply key
        · exact mul_nonneg (by linarith) (Real.rpow_nonneg hp0.le _)
        · apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply Real.rpow_le_rpow_of_exponent_le hp1.le
          have := exponent_ge_least_exponent L p hp h0
          have h2 : (leastPowerExponent L p : ℝ) ≤ (L1 D L.sc p : ℝ) := by exact_mod_cast this
          linarith
      · rw [if_neg h0, if_neg h0]
        exact key _ _ (div_nonneg (by linarith) (by positivity)) le_rfl
    · rw [if_neg hc, if_neg hc]
  unfold lo loG
  exact add_le_add (add_le_add hcp hpr) hor
end Formalism.MainNotions.G
