-- Prove2me | solution 1 for Kyprianou.Ch06.compoundPoissonClosedDivergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:37:03.778862+00:00
-- url     : https://prove2.me/submissions/0283fb62-f399-43b2-9911-455fb4e7f9d7

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Set Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

/-- A uniform positive lower bound for the nonnegative marginal probability
on the unit interval forces the closed Spitzer occupation integral to diverge. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (r : NNReal) (hBound : ∀ t : NNReal,
      ENNReal.ofReal (Real.exp (-(r:Real)*(t:Real))) ≤ P {w | X t w=0}) :
    NonnegativeOccupationDiverges P X := by
  let c := ENNReal.ofReal (Real.exp (-(r:Real)))
  have hc : c≠0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have hi : (∫⁻ t in Ioo (0:Real) 1, ENNReal.ofReal (1/t) ∂volume)=⊤ := by
    by_contra hn
    have hfinite : HasFiniteIntegral (fun t : Real => t^(-1:Real))
        (volume.restrict (Ioo (0:Real) 1)) := by
      rw [hasFiniteIntegral_iff_norm]
      have hEq : (∫⁻ t in Ioo (0:Real) 1, ENNReal.ofReal ‖t^(-1:Real)‖ ∂volume) =
          ∫⁻ t in Ioo (0:Real) 1, ENNReal.ofReal (1/t) ∂volume := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t ht
        change ENNReal.ofReal ‖t^(-1:Real)‖=ENNReal.ofReal (1/t)
        rw [Real.rpow_neg_one,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht.1.le),one_div]
      rw [hEq]
      exact lt_top_iff_ne_top.mpr hn
    have hInt : IntegrableOn (fun t : Real => t^(-1:Real)) (Ioo (0:Real) 1) :=
      ⟨(show Measurable (fun t : Real => t^(-1:Real)) by simp_rw [Real.rpow_neg_one]; fun_prop).aestronglyMeasurable,hfinite⟩
    have he := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) (by norm_num : (0:Real)<1)).mp hInt
    linarith
  have hle : (∫⁻ t in Ioo (0:Real) 1, c*ENNReal.ofReal (1/t) ∂volume) ≤
      ∫⁻ t in Ioo (0:Real) 1, ENNReal.ofReal (1/t)*P {w | 0≤X t.toNNReal w} ∂volume := by
    apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    change c*ENNReal.ofReal (1/t)≤ENNReal.ofReal (1/t)*P {w | 0≤X t.toNNReal w}
    rw [mul_comm c]
    apply mul_le_mul_right
    have ht' : (t.toNNReal:Real)=t := Real.coe_toNNReal t ht.1.le
    calc
      c ≤ ENNReal.ofReal (Real.exp (-(r:Real)*(t.toNNReal:Real))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.exp_le_exp,ht']
        nlinarith [mul_nonneg (show 0≤(r:Real) from r.coe_nonneg) (sub_nonneg.mpr ht.2.le)]
      _ ≤ P {w | X t.toNNReal w=0} := hBound _
      _ ≤ P {w | 0≤X t.toNNReal w} := measure_mono fun w hw => by
        change X t.toNNReal w=0 at hw
        exact le_of_eq hw.symm
  have hm : Measurable (fun t : Real => ENNReal.ofReal (1/t)) := (measurable_const.div measurable_id).ennreal_ofReal
  rw [lintegral_const_mul _ hm,hi,ENNReal.mul_top hc] at hle
  exact top_unique hle
