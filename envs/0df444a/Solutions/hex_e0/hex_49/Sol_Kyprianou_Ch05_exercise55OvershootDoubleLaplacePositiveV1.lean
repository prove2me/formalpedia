-- Prove2me | solution 1 for Kyprianou.Ch05.exercise55OvershootDoubleLaplacePositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:58:15.78479+00:00
-- url     : https://prove2.me/submissions/e18e6988-5bc8-4409-be1c-ffecc2d343bf

import Theorems.hex_a3.hex_2a.Thm_Kyprianou_Ch05_passageExponentGeKillingV1
import Theorems.hex_2a.hex_9a.Thm_Kyprianou_Ch05_passageWeightedPotentialFromFactorV1
import Theorems.hex_d7.hex_cf.Thm_Kyprianou_Ch05_exponentialOvershootMomentShiftV1
import Theorems.hex_02.hex_03.Thm_Kyprianou_Ch05_passageWeightedTailLaplaceV1
import Theorems.hex_3d.hex_28.Thm_Kyprianou_Ch05_killedPotential_expIntegrableOn
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_4c.hex_db.Thm_Kyprianou_Ch05_killedPotential_apply_nonneg_halfline
import Theorems.hex_1b.hex_aa.Thm_Kyprianou_Ch05_unkilledLaplaceExponentScalingBoundsV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (alpha beta q : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hbq : beta < q)
    (hc : 0 < alpha + Phi q) :
    (∫ x in Ioi (0 : Real), Real.exp (-q*x) *
      exponentialOvershootMoment P Y death alpha beta x ∂volume) =
      (1 - (alpha + Phi beta) / (alpha + Phi q)) / (q-beta) := by
  have hq : 0 < q := hb.trans_lt hbq
  have hp (b : ℝ) (h : 0 ≤ b) : 0 ≤ Phi b :=
    passageExponentGeKillingV1 0 d Pi Phi hTriplet b h
  have hscale := unkilledLaplaceExponentScalingBoundsV1 d Pi Phi hTriplet
  have hL (t : NNReal) (b : ℝ) (h : 0 ≤ b) :
      (∫ w, Real.exp (-b * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi b - 0)) := by
    simpa using hLaplaceLaw t b h
  by_cases hcB : 0 < alpha + Phi beta
  · have hi (b : ℝ) (h : 0 ≤ b) (hc' : 0 < alpha + Phi b) :
        Integrable (fun z => Real.exp (-b*z)) (U alpha) := by
      simpa using killedPotential_expIntegrableOn P Y Yleft death d Pi Phi U
        hKilled hTriplet hLaplaceLaw hPotential hLeft alpha b ha h hc' univ
    have hreal (b : ℝ) (h : 0 ≤ b) :
        (∫ z, Real.exp (-b*z) ∂(U alpha)) = (alpha + Phi b)⁻¹ := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun z => Real.exp_nonneg (-b*z)) (by fun_prop),
        killedPotential_laplaceTransform P Y death 0 d Pi Phi hKilled
          hTriplet hL U hPotential alpha ha b h,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal (add_nonneg ha (hp b h))]
    calc
      _ = ∫ x in Ioi (0 : ℝ), (alpha + Phi beta) *
          (Real.exp ((beta-q)*x) * (∫ z in Ioi x, Real.exp (-beta*z) ∂(U alpha))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change Real.exp (-q*x) * exponentialOvershootMoment P Y death alpha beta x = _
        rw [exponentialOvershootMomentShiftV1,
          passageWeightedPotentialFromFactorV1 P Y death 0 d Pi Phi hKilled
            hTriplet hL alpha beta x ha hb hx.le U hPotential hcB]
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
        rw [show -q*x + beta*x = (beta-q)*x by ring]
        ring
      _ = _ := by
        rw [integral_const_mul, passageWeightedTailLaplaceV1 (U alpha) beta q hb hbq
          (killedPotential_apply_nonneg_halfline P Y death 0 d Pi Phi hKilled
            hTriplet hL U hPotential alpha ha) (hi beta hb hcB) (hi q hq.le hc),
          hreal beta hb, hreal q hq.le]
        field_simp [ne_of_gt hcB, ne_of_gt hc, ne_of_gt (sub_pos.mpr hbq)] <;> ring
  · have hbzero : alpha + Phi beta = 0 := by linarith [hp beta hb]
    have ha0 : alpha = 0 := by linarith [hp beta hb]
    have hpb : Phi beta = 0 := by linarith
    have hb0 : beta = 0 := by
      by_contra! hn
      have hpos : 0 < beta := lt_of_le_of_ne hb (Ne.symm hn)
      have hbound := hscale.2 (q/beta) beta
        (by rw [le_div_iff₀ hpos]; simpa using hbq.le) hpos
      rw [div_mul_cancel₀ q (ne_of_gt hpos), hpb, mul_zero] at hbound
      linarith
    have h1 : 0 < Phi 1 := by
      by_cases hle : q ≤ 1
      · have := hscale.1 hq (by
          change (0 : ℝ) < 1
          exact zero_lt_one) hle
        linarith
      · have := hscale.2 q 1 (le_of_lt (lt_of_not_ge hle)) zero_lt_one
        rw [mul_one] at this
        by_contra! hn
        linarith [mul_nonpos_of_nonneg_of_nonpos hq.le hn]
    have hM (x : ℝ) : exponentialOvershootMoment P Y death alpha beta x = 1 := by
      unfold exponentialOvershootMoment
      rw [ha0, hb0]
      have he : (fun w : Omega => if PassageFinite Y death x w then
          Real.exp (-(0:ℝ)*(passageFiniteTime Y death x w : ℝ) -
            0*passageOvershoot Y death x w) else 0) =ᵐ[P] fun _ => 1 := by
        filter_upwards [unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi
          hKilled hLaplaceLaw h1 x] with w hw
        simp [hw]
      rw [integral_congr_ae he]
      simp
    simp_rw [hM, mul_one, hbzero, zero_div, sub_zero, hb0]
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hq)] <;> simp
