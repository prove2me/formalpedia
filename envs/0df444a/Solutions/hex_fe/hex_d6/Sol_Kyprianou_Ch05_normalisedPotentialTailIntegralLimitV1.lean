-- Prove2me | solution 1 for Kyprianou.Ch05.normalisedPotentialTailIntegralLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:27:18.464239+00:00
-- url     : https://prove2.me/submissions/ea944fc6-3489-4dad-a0b0-607c335193f8

import Theorems.hex_73.hex_aa.Thm_Kyprianou_Ch05_gammaReferenceAllPositiveMassV1
import Theorems.hex_c0.hex_a4.Thm_Kyprianou_Ch05_scaledPotentialPositiveMassDataV1
import Theorems.hex_65.hex_12.Thm_Kyprianou_Ch05_positiveCumulativeIntervalMassLimitV1
import Theorems.hex_d2.hex_69.Thm_Kyprianou_Ch05_varyingIncreasingIntervalIntegralLimitV1
import Theorems.hex_54.hex_2e.Thm_Kyprianou_Ch05_normalisedTailUniformOnCompactV1
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Normalised potential-tail integrals converge to their Gamma reference integrals. -/
theorem solution (U Pi : Measure Real) (k : Real → Real) (l : Filter Real) [l.IsCountablyGenerated]
    (alpha a b c : Real) (ha : 0 < alpha) (hα : alpha < 1)
    (hA : 0 < a) (hB : 0 < b) (hbc : b < c) (hc : c < 1)
    (hp : ∀ᶠ x in l, 0 < x ∧ 0 < k x)
    (hfin : ∀ t : Real, 0 < t → positiveLaplace U t < ⊤)
    (hPi : (∫⁻ z in Ioi (0 : Real), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤)
    (hCum : ∀ r : Real, 0 < r → Tendsto
      (fun x => (U (Icc 0 (r*x))).toReal*k x) l
      (nhds (r^alpha/Real.Gamma (1+alpha))))
    (hTail : ∀ r : Real, 0 < r → Tendsto
      (fun x => (Pi (Ioi (r*x))).toReal/k x) l
      (nhds (r^(-alpha)/Real.Gamma (1-alpha)))) :
    Tendsto (fun x => ∫ z in Ioc (1-c) (1-b), (Pi (Ioi ((1+a-z)*x))).toReal/k x
        ∂(ENNReal.ofReal (k x) • Measure.map (fun v : Real => v/x) U)) l
      (nhds (∫ z in Ioc (1-c) (1-b), (1+a-z)^(-alpha)/Real.Gamma (1-alpha) ∂((volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(alpha-1)/Real.Gamma alpha))))) := by
  let M : Real → Measure Real := fun x => if 0 < x then
    ENNReal.ofReal (k x) • Measure.map (fun z : Real => z/x) U else 0
  let R := ((volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(alpha-1)/Real.Gamma alpha)))
  let F : Real → Real → Real := fun x z => (Pi (Ioi ((1+a-z)*x))).toReal/k x
  let g : Real → Real := fun z => (1+a-z)^(-alpha)/Real.Gamma (1-alpha)
  have hM := scaledPotentialPositiveMassDataV1 U k hfin
  have hR (r : Real) (hr : 0 < r) := gammaReferenceAllPositiveMassV1 alpha r ha hr
  have hCum' (r : Real) (hr : 0 < r) :
      Tendsto (fun x => (M x (Icc 0 r)).toReal) l (nhds (R (Icc 0 r)).toReal) := by
    rw [(hR r hr).2]
    apply (hCum r hr).congr'
    filter_upwards [hp] with x hx
    exact (hM.2 x r hx.1 hx.2.le hr).symm
  have hI := positiveCumulativeIntervalMassLimitV1 l M R hM.1
    (fun r hr => (hR r hr).1) hCum'
  have hL : 0 < 1-c := by linarith
  have hU : 0 < 1-b := by linarith
  have hLU : 1-c < 1-b := by linarith
  have hg : Measurable g := by unfold g; fun_prop
  have hG : ContinuousOn g (Icc (1-c) (1-b)) := by
    unfold g
    apply ContinuousOn.div_const
    apply (continuous_const.sub continuous_id).continuousOn.rpow_const
    intro z hz
    left
    change 1+a-z ≠ 0
    linarith [hz.2]
  have hGamma := Real.Gamma_pos_of_pos (by linarith : 0 < 1-alpha)
  have hmono : StrictMonoOn g (Icc (1-c) (1-b)) := by
    intro z hz v hv hzv
    apply div_lt_div_of_pos_right _ hGamma
    exact Real.rpow_lt_rpow_of_neg (by linarith [hv.2]) (by linarith) (neg_neg_of_pos ha)
  have hF : ∀ᶠ x in l, Measurable (F x) := by
    filter_upwards [hp] with x hx
    apply Measurable.div _ measurable_const
    apply Measurable.ennreal_toReal
    exact Monotone.measurable (fun z v hzv =>
      measure_mono (Ioi_subset_Ioi (by nlinarith [hx.1])))
  have hu (e : Real) (he : 0 < e) : ∀ᶠ x in l, ∀ z ∈ Ioc (1-c) (1-b),
      |F x z-g z| ≤ e := by
    have h := normalisedTailUniformOnCompactV1 Pi k l alpha (a+b) (a+c)
      ha hα (add_pos hA hB) (by linarith) hp hPi hTail e he
    filter_upwards [h] with x hx z hz
    exact (hx (1+a-z) ⟨by linarith [hz.2],by linarith [hz.1]⟩).le
  have hh := varyingIncreasingIntervalIntegralLimitV1 l M R (1-c) (1-b)
    hLU F g hg hG hmono (div_nonneg (Real.rpow_nonneg (by linarith) _) hGamma.le)
    hF (fun x => (measure_mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_left hL.le))).trans_lt (hM.1 x _ hU))
    ((measure_mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_left hL.le))).trans_lt (hR _ hU).1)
    (fun r hr => hI r _ (hL.trans_le hr.1) hr.2) hu
  apply hh.congr'
  filter_upwards [hp] with x hx
  simp only [M,if_pos hx.1,F]
