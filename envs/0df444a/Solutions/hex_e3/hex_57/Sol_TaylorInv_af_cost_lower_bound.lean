-- Prove2me | solution 1 for TaylorInv.af_cost_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T05:30:24.660958+00:00
-- url     : https://prove2.me/submissions/e94fb35e-d371-46d9-b250-cae782e76ec9

import Mathlib
import Definitions.hex_d1.hex_42.Def_TaylorInv_Policies

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
include hA

theorem density_nonnegative (j : Fin J) (e : ℝ) : 0 ≤ M.f j e := by
  by_cases h : e ∈ Set.Icc (M.lo j) (M.hi j)
  · exact (hA.ℓ_pos j).le.trans (hA.f_mem j e h).1
  · rw [hA.f_zero_off j e h]

theorem density_integrable (j : Fin J) : Integrable (M.f j) := by
  by_contra h
  have E := hA.f_integral j
  rw [integral_undef h] at E
  norm_num at E

theorem support_order (j : Fin J) : M.lo j ≤ M.hi j := by
  by_contra! h
  have hz : M.f j = fun _ => 0 := by
    funext x
    exact hA.f_zero_off j x (fun H => not_le_of_gt h (H.1.trans H.2))
  have E := hA.f_integral j
  rw [hz] at E
  simp at E

theorem critFrac_pos_le_one (hb : ∀ j, 0 < M.b j + M.h' j) (j : Fin J) :
    0 < M.critFrac j ∧ M.critFrac j ≤ 1 := by
  have h' : 0 ≤ M.h' j := hA.h₀_nonneg.trans (hA.h₀_le_h' j)
  have hbj : 0 < M.b j := by linarith [hb j,hA.h'_le_b j j]
  unfold Model.critFrac
  exact ⟨div_pos hbj (hb j),(div_le_one (hb j)).mpr (by linarith)⟩

theorem cdf_at_upper (j : Fin J) (ω : Ω) :
    M.condCDF j ω (M.meanShift j ω+M.hi j) = 1 := by
  unfold Model.condCDF
  rw [show M.meanShift j ω+M.hi j-M.meanShift j ω=M.hi j by ring]
  rw [← integral_indicator measurableSet_Iic]
  have E : (Set.Iic (M.hi j)).indicator (M.f j) = M.f j := by
    funext x
    by_cases h : x ∈ Set.Iic (M.hi j)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h,hA.f_zero_off j x (fun H => h H.2)]
  rw [E]
  exact hA.f_integral j

theorem cdf_below_lower (j : Fin J) (ω : Ω) (z : ℝ)
    (hz : z < M.meanShift j ω+M.lo j) : M.condCDF j ω z = 0 := by
  unfold Model.condCDF
  rw [← integral_indicator measurableSet_Iic]
  have E : (Set.Iic (z-M.meanShift j ω)).indicator (M.f j) = fun _ => 0 := by
    funext x
    by_cases h : x ∈ Set.Iic (z-M.meanShift j ω)
    · rw [Set.indicator_of_mem h]
      apply hA.f_zero_off j x
      intro H
      change x ≤ z-M.meanShift j ω at h
      linarith [H.1]
    · rw [Set.indicator_of_notMem h]
  rw [E]
  simp

/-- Bounded density and nonnegative demand support imply the linear
upper bound on the conditional CDF, including negative z. -/
theorem cdf_le_density_bound (j : Fin J) (ω : Ω) (z : ℝ)
    (hl : -M.meanShift j ω ≤ M.lo j) :
    M.condCDF j ω z ≤ M.u j * max z 0 := by
  let c := M.meanShift j ω
  let L : Set ℝ := Set.Iic (z-c)
  let R : Set ℝ := Set.Icc (-c) (z-c)
  have hf : Integrable (L.indicator (M.f j)) :=
    (density_integrable M hA j).integrableOn.integrable_indicator measurableSet_Iic
  have hg : Integrable (R.indicator (fun _ : ℝ => M.u j)) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact integrableOn_const (by
      dsimp [R]
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top) (by finiteness)
  have hn : 0 ≤ M.u j := (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)
  have hle : L.indicator (M.f j) ≤ R.indicator (fun _ => M.u j) := by
    intro x
    have H0 : 0 ≤ R.indicator (fun _ => M.u j) x := by
      by_cases hw : x ∈ R <;> simp [hw,hn]
    by_cases hL : x ∈ L
    · rw [Set.indicator_of_mem hL]
      by_cases hs : x ∈ Set.Icc (M.lo j) (M.hi j)
      · have hw : x ∈ R := ⟨hl.trans hs.1,hL⟩
        rw [Set.indicator_of_mem hw]
        exact (hA.f_mem j x hs).2
      · rw [hA.f_zero_off j x hs]
        exact H0
    · rw [Set.indicator_of_notMem hL]
      exact H0
  have H := integral_mono hf hg hle
  rw [integral_indicator measurableSet_Iic, integral_indicator_const _ measurableSet_Icc] at H
  change M.condCDF j ω z ≤ _ at H
  have HR : (volume : Measure ℝ).real R = max z 0 := by
    simp only [R,measureReal_def,Real.volume_Icc]
    rw [show z-c - -c = z by ring, ENNReal.toReal_ofReal']
  rwa [HR,smul_eq_mul,mul_comm (max z 0)] at H

#print axioms density_integrable
#print axioms cdf_at_upper
#print axioms cdf_le_density_bound
end TaylorInv

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)

include hA in
theorem density_le_uniform (j : Fin J) (e : ℝ) : M.f j e ≤ M.u j := by
  by_cases h : e ∈ Set.Icc (M.lo j) (M.hi j)
  · exact (hA.f_mem j e h).2
  · rw [hA.f_zero_off j e h]
    exact (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)

include hA in
theorem cdf_increment_bound (j : Fin J) (ω : Ω) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ M.condCDF j ω y - M.condCDF j ω x ∧
    M.condCDF j ω y - M.condCDF j ω x ≤ M.u j * (y-x) := by
  let c := M.meanShift j ω
  let I := Set.Ioc (x-c) (y-c)
  have hc : x-c ≤ y-c := sub_le_sub_right hxy c
  have hf := density_integrable M hA j
  have E : M.condCDF j ω y - M.condCDF j ω x = ∫ e in I, M.f j e := by
    unfold Model.condCDF
    rw [intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
      intervalIntegral.integral_of_le hc]
  rw [E]
  refine ⟨integral_nonneg (density_nonnegative M hA j),?_⟩
  have hI : volume I ≠ ⊤ := by simp [I,Real.volume_Ioc]
  calc
    _ ≤ ∫ _ in I, M.u j := integral_mono hf.integrableOn (integrableOn_const hI)
      (density_le_uniform M hA j)
    _ = _ := by
      simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,I,Real.volume_Ioc,smul_eq_mul]
      rw [show y-c-(x-c)=y-x by ring, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy),mul_comm]

include hA in
theorem cdf_continuous (j : Fin J) (ω : Ω) : Continuous (M.condCDF j ω) := by
  have hu : 0 ≤ M.u j := (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)
  let C : ℝ≥0 := ⟨M.u j,hu⟩
  apply LipschitzWith.continuous (K := C)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases le_total x y with h | h
  · obtain ⟨hn,H⟩ := cdf_increment_bound M hA j ω h
    simp only [Real.dist_eq]
    change |M.condCDF j ω x - M.condCDF j ω y| ≤ (C : ℝ) * |x-y|
    rw [abs_sub_comm (M.condCDF j ω x),abs_of_nonneg hn,abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact H
  · obtain ⟨hn,H⟩ := cdf_increment_bound M hA j ω h
    simp only [Real.dist_eq]
    change |M.condCDF j ω x - M.condCDF j ω y| ≤ (C : ℝ) * |x-y|
    rw [abs_of_nonneg hn,abs_of_nonneg (sub_nonneg.mpr h)]
    exact H

include hA hb in
theorem cdf_at_base_exact (j : Fin J) (ω : Ω) : M.condCDF j ω (M.baseStock j ω) = M.critFrac j := by
  let A : Set ℝ := {z | M.critFrac j ≤ M.condCDF j ω z}
  let l := M.meanShift j ω + M.lo j
  have hq := critFrac_pos_le_one M hA hb j
  have hne : A.Nonempty := ⟨M.meanShift j ω+M.hi j, by
    change M.critFrac j ≤ M.condCDF j ω (M.meanShift j ω+M.hi j)
    rw [cdf_at_upper M hA]
    exact hq.2⟩
  have hbd : BddBelow A := ⟨l,fun z hz => by
    by_contra! h
    change M.critFrac j ≤ M.condCDF j ω z at hz
    rw [cdf_below_lower M hA j ω z h] at hz
    exact hq.1.not_ge hz⟩
  have hcl : IsClosed A := isClosed_le continuous_const (cdf_continuous M hA j ω)
  let s := M.baseStock j ω
  have hl : M.critFrac j ≤ M.condCDF j ω s := hcl.csInf_mem hne hbd
  refine le_antisymm ?_ hl
  by_contra! H
  let gap := M.condCDF j ω s - M.critFrac j
  have hgap : 0 < gap := sub_pos.mpr H
  have hu : 0 ≤ M.u j := (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)
  let δ := gap/(M.u j+1)
  have hδ : 0 < δ := div_pos hgap (by positivity)
  have he : gap = M.u j*δ + δ := by
    dsimp [δ]
    field_simp [show M.u j+1 ≠ 0 by positivity]
    <;> ring
  have B := (cdf_increment_bound M hA j ω (show s-δ ≤ s by linarith)).2
  have hs : s-δ ∈ A := by
    change M.critFrac j ≤ M.condCDF j ω (s-δ)
    change M.condCDF j ω s - M.critFrac j = _ at he
    rw [show s-(s-δ)=δ by ring] at B
    linarith only [B,he,hδ]
  have F : s ≤ s-δ := csInf_le hbd hs
  linarith

#print axioms cdf_at_base_exact
end TaylorInv

open MeasureTheory

namespace InventoryCost

theorem upper_triangle (a b e : ℝ) (hab : a ≤ b) :
    max (e-b) 0-max (e-a) 0 + (if a<e then b-a else 0) =
      (Set.Ioc a b).indicator (fun x => b-x) e := by
  by_cases h : a<e
  · rw [if_pos h,max_eq_left (sub_nonneg.mpr h.le)]
    by_cases he : e≤b
    · rw [max_eq_right (sub_nonpos.mpr he),Set.indicator_of_mem (show e ∈ Set.Ioc a b from ⟨h,he⟩)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge he)),Set.indicator_of_notMem]
      · ring
      · exact fun E => he E.2
  · have H : e≤a := le_of_not_gt h
    rw [if_neg h,max_eq_right (sub_nonpos.mpr H),max_eq_right (sub_nonpos.mpr (H.trans hab)),
      Set.indicator_of_notMem]
    · ring
    · exact fun E => h E.1

theorem lower_triangle (a b e : ℝ) (hab : b ≤ a) :
    max (e-b) 0-max (e-a) 0 + (if a<e then b-a else 0) =
      (Set.Ioc b a).indicator (fun x => x-b) e := by
  by_cases h : a<e
  · rw [if_pos h,max_eq_left (sub_nonneg.mpr h.le),
      max_eq_left (sub_nonneg.mpr (hab.trans h.le)),Set.indicator_of_notMem]
    · ring
    · exact fun E => h.not_ge E.2
  · have H : e≤a := le_of_not_gt h
    rw [if_neg h,max_eq_right (sub_nonpos.mpr H)]
    by_cases he : b<e
    · rw [max_eq_left (sub_nonneg.mpr he.le),Set.indicator_of_mem (show e ∈ Set.Ioc b a from ⟨he,H⟩)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt he)),Set.indicator_of_notMem]
      · ring
      · exact fun E => he E.1

theorem bound_triangle (f : ℝ → ℝ) (hf : Integrable f) (a b u : ℝ) (hab : a ≤ b)
    (hf₀ : ∀ e, 0 ≤ f e) (hf₁ : ∀ e, f e ≤ u) (descending : Bool) :
    let k (e : ℝ) := if descending then b-e else e-a
    0 ≤ (∫ e in Set.Ioc a b, k e * f e) ∧
      (∫ e in Set.Ioc a b, k e * f e) ≤ u*(b-a)^2/2 := by
  let k (e : ℝ) := if descending then b-e else e-a
  have hk : Continuous k := by unfold k; split <;> fun_prop
  have hk₀ (e : ℝ) (he : e ∈ Set.Ioc a b) : 0 ≤ k e := by
    unfold k
    split <;> exact sub_nonneg.mpr (by first | exact he.2 | exact he.1.le)
  have hi : IntervalIntegrable (fun e => f e * k e) volume a b :=
    hf.intervalIntegrable.mul_continuousOn hk.continuousOn
  have hi' : IntegrableOn (fun e => k e * f e) (Set.Ioc a b) := by
    simpa [mul_comm] using hi.1
  have hg : IntervalIntegrable (fun e => u*k e) volume a b :=
    (continuous_const.mul hk).intervalIntegrable _ _
  have E : (∫ e in a..b,k e) = (b-a)^2/2 := by
    have hc (z : ℝ) : IntervalIntegrable (fun _ : ℝ => z) volume a b :=
      continuous_const.intervalIntegrable _ _
    have hid : IntervalIntegrable (fun e : ℝ => e) volume a b :=
      continuous_id.intervalIntegrable _ _
    unfold k
    split
    · rw [intervalIntegral.integral_sub (hc _) hid,intervalIntegral.integral_const,integral_id]
      simp only [smul_eq_mul]
      ring
    · rw [intervalIntegral.integral_sub hid (hc _),intervalIntegral.integral_const,integral_id]
      simp only [smul_eq_mul]
      ring
  change 0 ≤ (∫ e in Set.Ioc a b,k e*f e) ∧
    (∫ e in Set.Ioc a b,k e*f e) ≤ u*(b-a)^2/2
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun e he => mul_nonneg (hk₀ e he) (hf₀ e)),?_⟩
  calc
    _ ≤ ∫ e in Set.Ioc a b,u*k e := setIntegral_mono_on hi' hg.1 measurableSet_Ioc
      (fun e he => by simpa [mul_comm] using mul_le_mul_of_nonneg_right (hf₁ e) (hk₀ e he))
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const_mul,E]
      ring

#print axioms upper_triangle
#print axioms lower_triangle
#print axioms bound_triangle
end InventoryCost

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)

include hA in
theorem mul_density_integrable (j : Fin J) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun e => g e * M.f j e) := by
  let I := Set.Icc (M.lo j) (M.hi j)
  have hI : MeasurableSet I := measurableSet_Icc
  have H := ((density_integrable M hA j).integrableOn :
    IntegrableOn (M.f j) I).mul_continuousOn hg.continuousOn isCompact_Icc
  have E : I.indicator (fun e => M.f j e * g e) = (fun e => g e * M.f j e) := by
    funext e
    by_cases h : e ∈ I
    · simp [Set.indicator_of_mem h,mul_comm]
    · simp [Set.indicator_of_notMem h,hA.f_zero_off j e h]
  rw [← E]
  exact H.integrable_indicator hI

include hA hb in
theorem newsvendor_quadratic (j : Fin J) (ω : Ω) (z : ℝ) :
    let s := M.baseStock j ω
    0 ≤ M.newsvendor j ω z - M.newsvendor j ω s ∧
      M.newsvendor j ω z - M.newsvendor j ω s ≤ (z-s)^2/(2*M.pc j) := by
  let c := M.meanShift j ω
  let s := M.baseStock j ω
  let a := s-c
  let b := z-c
  let q := M.b j+M.h' j
  let f := M.f j
  let h (t e : ℝ) := max (e-t) 0
  let I := Set.Ioi a
  let tail : ℝ := ∫ e in I, f e
  have hq : 0 < q := hb j
  have hu : 0 < M.u j := (hA.ℓ_pos j).trans_le (hA.ℓ_le_u j)
  have hf : Integrable f := density_integrable M hA j
  have hi (t : ℝ) : Integrable (fun e => h t e * f e) :=
    mul_density_integrable M hA j _ (by unfold h; fun_prop)
  have hg (w : ℝ) :
      Integrable (fun e => (M.h' j * max (w-(c+e)) 0 + M.b j * max (c+e-w) 0)*f e) :=
    mul_density_integrable M hA j _ (by fun_prop)
  have htail : tail = 1 - M.critFrac j := by
    have H := integral_add_compl (s := Set.Iic a) measurableSet_Iic hf
    have Ha : (∫ e in Set.Iic a, f e) = M.critFrac j := cdf_at_base_exact M hA hb j ω
    rw [Ha,Set.compl_Iic] at H
    change M.critFrac j + tail = ∫ e, M.f j e at H
    rw [hA.f_integral j] at H
    linarith
  have cht : M.h' j = q*tail := by
    rw [htail]
    unfold Model.critFrac
    change M.h' j = q*(1-M.b j/q)
    field_simp [hq.ne']
    dsimp [q]
    ring
  let L (e : ℝ) := I.indicator (fun _ => b-a) e
  let R (e : ℝ) := (h b e-h a e)+L e
  have hL : Integrable (fun e => L e*f e) := by
    have H := (hf.const_mul (b-a)).integrableOn.integrable_indicator (s := I) measurableSet_Ioi
    have E : (fun e => L e*f e) = I.indicator (fun e => (b-a)*f e) := by
      funext e
      by_cases he : e ∈ I <;> simp [L,he]
    rw [E]
    exact H
  have HL : (∫ e, L e*f e) = (b-a)*tail := by
    have E : (fun e => L e*f e) = I.indicator (fun e => (b-a)*f e) := by
      funext e
      by_cases he : e ∈ I <;> simp [L,he]
    rw [E, integral_indicator measurableSet_Ioi,integral_const_mul]
  have HD : M.newsvendor j ω z - M.newsvendor j ω s = q * ∫ e, R e*f e := by
    have hsplit (w : ℝ) : M.newsvendor j ω w =
        ∫ e, (M.h' j*(w-(c+e)) + q*h (w-c) e)*f e := by
      unfold Model.newsvendor
      apply integral_congr_ae
      filter_upwards with e
      dsimp [h,q,c,f]
      have E : max (w-(M.meanShift j ω+e)) 0 =
          w-(M.meanShift j ω+e) + max (M.meanShift j ω+e-w) 0 := by
        by_cases H : w ≤ M.meanShift j ω+e
        · rw [max_eq_right (sub_nonpos.mpr H),max_eq_left (sub_nonneg.mpr H)]
          ring
        · have H' := le_of_not_ge H
          rw [max_eq_left (sub_nonneg.mpr H'),max_eq_right (sub_nonpos.mpr H')]
          ring
      rw [E,show e-(w-M.meanShift j ω)=M.meanShift j ω+e-w by ring]
      ring
    have hval (w : ℝ) : M.newsvendor j ω w =
        (∫ e, (M.h' j*(w-(c+e)))*f e) + q*(∫ e,h (w-c) e*f e) := by
      rw [hsplit]
      have H := mul_density_integrable M hA j (fun e => M.h' j*(w-(c+e))) (by fun_prop)
      have E : (fun e => (M.h' j*(w-(c+e)) + q*h (w-c) e)*f e) =
          (fun e => (M.h' j*(w-(c+e)))*f e) +
          (fun e => q*(h (w-c) e*f e)) := by
        funext e
        simp only [Pi.add_apply]
        ring
      rw [E,integral_add' H ((hi (w-c)).const_mul q),integral_const_mul]
    have Hconst : (∫ e,(M.h' j*(z-(c+e)))*f e) - (∫ e,(M.h' j*(s-(c+e)))*f e)
        = M.h' j*(z-s) := by
      have HB (w : ℝ) := mul_density_integrable M hA j (fun e => M.h' j*(w-(c+e))) (by fun_prop)
      rw [← integral_sub (HB z) (HB s)]
      calc
        _ = ∫ e, (M.h' j*(z-s))*f e := by apply integral_congr_ae; filter_upwards with e; ring
        _ = _ := by rw [integral_const_mul]; change M.h' j*(z-s)*(∫ e,M.f j e)=_; rw [hA.f_integral j,mul_one]
    rw [hval,hval]
    have HR : (∫ e, R e*f e) =
        (∫ e,h b e*f e) - (∫ e,h a e*f e) + (b-a)*tail := by
      have E : (fun e => R e*f e) =
          ((fun e => h b e*f e) - (fun e => h a e*f e)) + fun e => L e*f e := by
        funext e
        simp only [Pi.add_apply,Pi.sub_apply,R]
        ring
      rw [E,integral_add' ((hi b).sub (hi a)) hL,integral_sub' (hi b) (hi a),HL]
    rw [HR]
    change _ + q*(∫ e,h b e*f e) - (_ + q*(∫ e,h a e*f e)) = _
    have E : b-a=z-s := by dsimp [a,b]; ring
    rw [E]
    calc
      _ = ((∫ e,(M.h' j*(z-(c+e)))*f e) - (∫ e,(M.h' j*(s-(c+e)))*f e)) +
          q*((∫ e,h b e*f e) - (∫ e,h a e*f e)) := by ring
      _ = _ := by rw [Hconst,cht]; ring
  have HR : 0 ≤ (∫ e,R e*f e) ∧ (∫ e,R e*f e) ≤ M.u j*(b-a)^2/2 := by
    have P := density_nonnegative M hA j
    have U := density_le_uniform M hA j
    have EL (e : ℝ) : L e = if a<e then b-a else 0 := by
      by_cases he : a<e <;> simp [L,I,he]
    have move {d g : ℝ} (k : ℝ → ℝ)
        (he : ∀ e, R e = (Set.Ioc d g).indicator k e) :
        (∫ e,R e*f e) = ∫ e in Set.Ioc d g,k e*f e := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with e
      rw [he e]
      by_cases H : e ∈ Set.Ioc d g <;> simp [H]
    rcases le_total a b with hab|hab
    · rw [move (fun e => b-e) (fun e => by simp only [R,h,EL]; exact InventoryCost.upper_triangle a b e hab)]
      exact InventoryCost.bound_triangle f hf a b _ hab P U true
    · rw [move (fun e => e-b) (fun e => by simp only [R,h,EL]; exact InventoryCost.lower_triangle a b e hab)]
      simpa only [Bool.false_eq_true,if_false,← neg_sub b a,neg_sq] using InventoryCost.bound_triangle f hf b a _ hab P U false
  change 0 ≤ M.newsvendor j ω z - M.newsvendor j ω s ∧
    M.newsvendor j ω z - M.newsvendor j ω s ≤ (z-s)^2/(2*M.pc j)
  rw [HD]
  refine ⟨mul_nonneg hq.le HR.1,?_⟩
  have E : b-a=z-s := by dsimp [a,b]; ring
  rw [E] at HR
  calc
    _ ≤ q*(M.u j*(z-s)^2/2) := mul_le_mul_of_nonneg_left HR.2 hq.le
    _ = _ := by
      unfold Model.pc
      change q*(M.u j*(z-s)^2/2)=(z-s)^2/(2*(1/(q*M.u j)))
      field_simp [hq.ne',hu.ne']
      <;> ring

#print axioms newsvendor_quadratic
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace InventoryCost

theorem integral_abs_interval_lower (a b z : ℝ) (hab : a≤b) :
    ((b-a)/2)^2 ≤ ∫ e in Set.Icc a b, |z-e| := by
  let w := min b (max a z)
  have hwa : a≤w := le_min hab (le_max_left _ _)
  have hwb : w≤b := min_le_left _ _
  have E (e : ℝ) (he : e ∈ Set.Icc a b) : |w-e|≤|z-e| := by
    rcases le_total z a with h|h
    · have hW : w=a := by dsimp [w]; rw [max_eq_left h,min_eq_right hab]
      rw [hW,abs_of_nonpos (sub_nonpos.mpr he.1),abs_of_nonpos (sub_nonpos.mpr (h.trans he.1))]
      linarith
    · rcases le_total z b with h'|h'
      · have hW : w=z := by dsimp [w]; rw [max_eq_right h,min_eq_right h']
        rw [hW]
      · have hW : w=b := by dsimp [w]; rw [max_eq_right h,min_eq_left h']
        rw [hW,abs_of_nonneg (sub_nonneg.mpr he.2),abs_of_nonneg (sub_nonneg.mpr (he.2.trans h'))]
        linarith
  have H (s : ℝ) : Continuous (fun e : ℝ => |s-e|) := by fun_prop
  have hmon : (∫ e in Set.Icc a b, |w-e|) ≤ ∫ e in Set.Icc a b, |z-e| :=
    setIntegral_mono_on ((H w).continuousOn.integrableOn_compact isCompact_Icc)
      ((H z).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc E
  refine le_trans ?_ hmon
  have Hi (x y : ℝ) : IntervalIntegrable (fun e : ℝ => |w-e|) volume x y :=
    (H w).intervalIntegrable _ _
  have hI1 : (∫ e in a..w, |w-e|) = (w-a)^2/2 := by
    calc
      _ = ∫ e in a..w, w-e := by
        apply intervalIntegral.integral_congr
        intro e he
        rw [Set.uIcc_of_le hwa] at he
        exact abs_of_nonneg (sub_nonneg.mpr he.2)
      _ = _ := by
        have Hc : IntervalIntegrable (fun _ : ℝ => w) volume a w := continuous_const.intervalIntegrable _ _
        have Hi' : IntervalIntegrable (fun e : ℝ => e) volume a w := continuous_id.intervalIntegrable _ _
        rw [intervalIntegral.integral_sub Hc Hi',intervalIntegral.integral_const,integral_id]
        simp only [smul_eq_mul]
        ring
  have hI2 : (∫ e in w..b, |w-e|) = (b-w)^2/2 := by
    calc
      _ = ∫ e in w..b, e-w := by
        apply intervalIntegral.integral_congr
        intro e he
        rw [Set.uIcc_of_le hwb] at he
        change |w-e|=e-w
        rw [abs_of_nonpos (sub_nonpos.mpr he.1)]
        ring
      _ = _ := by
        have Hc : IntervalIntegrable (fun _ : ℝ => w) volume w b := continuous_const.intervalIntegrable _ _
        have Hi' : IntervalIntegrable (fun e : ℝ => e) volume w b := continuous_id.intervalIntegrable _ _
        rw [intervalIntegral.integral_sub Hi' Hc,intervalIntegral.integral_const,integral_id]
        simp only [smul_eq_mul]
        ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_add_adjacent_intervals (Hi a w) (Hi w b),hI1,hI2]
  nlinarith only [sq_nonneg (2*w-a-b)]
end InventoryCost

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

include hA in
theorem newsvendor_support_lower (j : Fin J) (ω : Ω) (z : ℝ) :
    M.hMin * M.ℓ j * ((M.hi j-M.lo j)/2)^2 ≤ M.newsvendor j ω z := by
  letI : Nonempty (Fin J) := ⟨j⟩
  let S := Set.Icc (M.lo j) (M.hi j)
  let c := M.meanShift j ω
  let g (e : ℝ) := M.h' j*max (z-(c+e)) 0+M.b j*max (c+e-z) 0
  have hl : 0 ≤ M.hMin := le_ciInf (fun i => hA.h₀_nonneg.trans (hA.h₀_le_h' i))
  have hh : M.hMin ≤ M.h' j := ciInf_le (Set.finite_range M.h').bddBelow j
  have hb : M.hMin ≤ M.b j := hh.trans (hA.h'_le_b j j)
  have hw (e : ℝ) : M.hMin*|(z-c)-e|≤g e := by
    have E : (z-c)-e=z-(c+e) := by ring
    rw [E]
    rcases le_total z (c+e) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),show -(z-(c+e))=c+e-z by ring]
      unfold g
      simp only [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      unfold g
      simp only [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h)
  have hg (e : ℝ) : 0≤g e := (mul_nonneg hl (abs_nonneg _)).trans (hw e)
  have hi : Integrable (fun e => g e*M.f j e) :=
    mul_density_integrable M hA j _ (by unfold g; fun_prop)
  have Hk : Continuous (fun e : ℝ => (M.hMin*M.ℓ j)*|(z-c)-e|) := by fun_prop
  calc
    _ ≤ (M.hMin*M.ℓ j)*(∫ e in S, |(z-c)-e|) :=
      mul_le_mul_of_nonneg_left (InventoryCost.integral_abs_interval_lower (M.lo j) (M.hi j) (z-c)
        (support_order M hA j)) (mul_nonneg hl (hA.ℓ_pos j).le)
    _ = ∫ e in S,(M.hMin*M.ℓ j)*|(z-c)-e| := by rw [integral_const_mul]
    _ ≤ ∫ e in S,g e*M.f j e := by
      refine setIntegral_mono_on (Hk.continuousOn.integrableOn_compact isCompact_Icc) hi.integrableOn
        measurableSet_Icc (fun e he => ?_)
      have H := mul_le_mul (hw e) (hA.f_mem j e he).1 (hA.ℓ_pos j).le (hg e)
      convert H using 1 <;> ring
    _ ≤ _ := setIntegral_le_integral hi (.of_forall fun e => mul_nonneg (hg e) (density_nonnegative M hA j e))

include hA in
theorem AF_linear_full :
    ∀ ω, M.costAFGiven ω = ∑ j,M.newsvendor j ω (M.baseStock j ω) ∧
      M.hMin * ∑ j,M.ℓ j*((M.hi j-M.lo j)/2)^2 ≤ M.costAFGiven ω := by
  intro ω
  have E : M.costAFGiven ω = ∑ j,M.newsvendor j ω (M.baseStock j ω) := by
    simp [Model.costAFGiven,Model.cost]
  refine ⟨E,?_⟩
  rw [E,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => by
    simpa only [mul_assoc] using newsvendor_support_lower M hA j ω (M.baseStock j ω))

#print axioms InventoryCost.integral_abs_interval_lower
#print axioms AF_linear_full
end TaylorInv

open MeasureTheory ProbabilityTheory TaylorInv

theorem solution {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ) :
    ∀ ω, M.costAFGiven ω = ∑ j, M.newsvendor j ω (M.baseStock j ω) ∧
      M.hMin * ∑ j, M.ℓ j * ((M.hi j - M.lo j) / 2) ^ 2 ≤ M.costAFGiven ω :=
  AF_linear_full M hA

#print axioms solution
