-- Prove2me | solution 2 for OpenProblems.QEDE013.claim
-- status  : ACCEPTED   (disprove)
-- author  : @marwahaha
-- created : 2026-12-08T05:26:25.341093+00:00
-- url     : https://prove2.me/submissions/3e6ce064-7b69-4515-af1a-e236cc14b4f7

import Theorems.hex_cd.hex_9b.Thm_Helfgott_norm_Schar_le_book
import Definitions.hex_9d.hex_ec.Def_QED_E013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Complex
open scoped Topology ComplexConjugate

noncomputable section

def periodB : ℝ := 2 * Real.pi
def modeB (k : ℤ) (x : ℝ) : ℂ := Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)
def avgB (f : ℝ → ℂ) : ℂ := (1 / (periodB : ℂ)) * ∫ x in (0:ℝ)..periodB, f x
def meanB (f : ℝ → ℝ) : ℝ := (1 / periodB) * ∫ x in (0:ℝ)..periodB, f x

instance periodB_posFact : Fact (0 < periodB) := ⟨by unfold periodB; positivity⟩
lemma periodB_pos : 0 < periodB := Fact.out

lemma modeB_norm (k : ℤ) (x : ℝ) : ‖modeB k x‖ = 1 := by
  simp [modeB, Complex.norm_exp, Complex.mul_re]

lemma modeB_add (k l : ℤ) (x : ℝ) : modeB (k + l) x = modeB k x * modeB l x := by
  unfold modeB
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

lemma modeB_zero (x : ℝ) : modeB 0 x = 1 := by simp [modeB]

lemma modeB_neg (k : ℤ) (x : ℝ) : conj (modeB k x) = modeB (-k) x := by
  rw [modeB, ← Complex.exp_conj]
  simp [modeB]

lemma modeB_cont (k : ℤ) : Continuous (modeB k) := by
  unfold modeB
  fun_prop

lemma modeB_circle (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle periodB) = modeB k x := by
  rw [fourier_coe_apply]
  unfold modeB periodB
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

lemma modeB_deriv (k : ℤ) (x : ℝ) :
    HasDerivAt (modeB k) (((k:ℂ)*Complex.I)*modeB k x) x := by
  have H := hasDerivAt_fourier periodB k x
  simp_rw [modeB_circle] at H
  have h : (2*(Real.pi:ℂ)*Complex.I*(k:ℂ)/(periodB:ℂ))=(k:ℂ)*Complex.I := by
    unfold periodB
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring
  simpa only [h] using H

lemma modeB_at_period (k : ℤ) : modeB k periodB = 1 := by
  rw [←modeB_circle, AddCircle.coe_period]
  exact fourier_eval_zero k

lemma modeB_at_zero (k : ℤ) : modeB k 0 = 1 := by simp [modeB]

lemma avgB_mode (k : ℤ) : avgB (modeB k) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [modeB_zero, if_pos rfl, avgB, intervalIntegral.integral_const, sub_zero, real_smul]
    field_simp [periodB_pos.ne']
    norm_num
  · have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=periodB) (f := modeB k) (f' := fun x => (k:ℂ)*Complex.I*modeB k x)
      (fun x _ => modeB_deriv k x)
      ((continuous_const.mul (modeB_cont k)).intervalIntegrable _ _)
    rw [modeB_at_period,modeB_at_zero,sub_self,intervalIntegral.integral_const_mul] at H
    rcases mul_eq_zero.mp H with h | h
    · exact False.elim ((mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero) h)
    · simp [avgB, h, hk]

lemma fcB_eq (f : ℝ → ℝ) (k : ℤ) :
    fc f k = avgB (fun x => (f x : ℂ)*modeB (-k) x) := by
  unfold fc avgB periodB modeB
  simp [neg_mul]

lemma avgB_const_mul (z : ℂ) (f : ℝ → ℂ) :
    avgB (fun x => z*f x)=z*avgB f := by
  unfold avgB
  rw [intervalIntegral.integral_const_mul]
  ring

lemma meanB_re (f : ℝ → ℝ) (hf : Continuous f) :
    (avgB (fun x => (f x : ℂ))).re = meanB f := by
  have H := intervalIntegral_re (μ:=volume) ((Complex.continuous_ofReal.comp hf).intervalIntegrable 0 periodB)
  unfold avgB meanB
  have h : (1/(periodB:ℂ))=((1/periodB:ℝ):ℂ) := by push_cast; rfl
  rw [h, Complex.re_ofReal_mul]
  change (∫ x in (0:ℝ)..periodB, f x) = (∫ x in (0:ℝ)..periodB, (f x:ℂ)).re at H
  rw [←H]

lemma fcB_on (f : ℝ → ℝ) (k : ℤ) :
    fc f k = fourierCoeffOn periodB_pos (fun x => (f x:ℂ)) k := by
  rw [fcB_eq, fourierCoeffOn_eq_integral]
  unfold avgB
  simp only [real_smul, smul_eq_mul, sub_zero, ofReal_div, ofReal_one]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [fourier_coe_apply,sub_zero]
  rw [← fourier_coe_apply (T:=periodB),modeB_circle]
  exact mul_comm _ _

lemma fcB_conj (f : ℝ → ℝ) (hf : Continuous f) (k : ℤ) :
    conj (fc f k)=fc f (-k) := by
  rw [fcB_eq,fcB_eq,avgB,avgB]
  rw [map_mul, ← intervalIntegral_conj]
  congr 1
  · simp
  · apply intervalIntegral.integral_congr
    intro x _
    simp [modeB_neg]

lemma fcB_bound (f : ℝ → ℝ) (hf : Continuous f) (k : ℤ) :
    ‖fc f k‖ ≤ meanB (fun x => |f x|) := by
  rw [fcB_eq,avgB,meanB,norm_mul]
  have hpos : 0 ≤ (1/periodB:ℝ) := div_nonneg zero_le_one periodB_pos.le
  have hnorm : ‖(1/(periodB:ℂ))‖ = 1/periodB := by
    simp [Complex.norm_real, abs_of_pos periodB_pos]
  rw [hnorm]
  apply mul_le_mul_of_nonneg_left _ hpos
  calc
    ‖∫ x in (0:ℝ)..periodB, (f x : ℂ)*modeB (-k) x‖ ≤
        ∫ x in (0:ℝ)..periodB, ‖(f x : ℂ)*modeB (-k) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm periodB_pos.le
    _ = _ := by simp [norm_mul,modeB_norm,Complex.norm_real,Real.norm_eq_abs]

lemma fcB_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hp : f periodB = f 0)
    {k : ℤ} (hk : k ≠ 0) : fc (deriv f) k = ((k:ℂ)*Complex.I)*fc f k := by
  rw [fcB_on,fcB_on]
  let g : ℝ → ℂ := fun x => (f x:ℂ)
  let g' : ℝ → ℂ := fun x => ((deriv f x : ℝ):ℂ)
  have hg (x : ℝ) : HasDerivAt g (g' x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      ((hf.differentiable (by norm_num) x).hasDerivAt)
  have hg' : Continuous g' :=
    Complex.continuous_ofReal.comp (hf.continuous_deriv (by norm_num))
  have Eq := fourierCoeffOn_of_hasDerivAt (f := g) (f' := g') periodB_pos hk
    (fun x _ => hg x) (hg'.intervalIntegrable 0 periodB)
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hb : g periodB - g 0 = 0 := by simp [g,hp]
  rw [hb,mul_zero,zero_sub] at Eq
  simp only [Complex.ofReal_zero,sub_zero] at Eq
  simp only [periodB,Complex.ofReal_mul,Complex.ofReal_ofNat] at Eq
  change fourierCoeffOn periodB_pos g' k = ((k:ℂ)*Complex.I)*fourierCoeffOn periodB_pos g k
  field_simp [Real.pi_ne_zero,Complex.I_ne_zero,hkC] at Eq
  change fourierCoeffOn periodB_pos g k * Complex.I * (k:ℂ) = fourierCoeffOn periodB_pos g' k at Eq
  linear_combination -Eq

end
end OpenProblems.QEDE013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Complex
open scoped Topology

noncomputable section

def BurgSmooth (f : ℝ → ℝ) : Prop := (∀ n : ℕ, ContDiff ℝ n f) ∧ Function.Periodic f periodB

lemma burg_deriv_periodic {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hp : Function.Periodic f periodB) : Function.Periodic (deriv f) periodB := by
  intro x
  have H (y : ℝ) : HasDerivAt f (deriv f (x+periodB)) x := by
    have hh := ((hf (x+periodB)).hasDerivAt.comp x ((hasDerivAt_id x).add_const periodB))
    have he : (f ∘ fun x : ℝ => x+periodB)=f := funext hp
    simpa only [id_eq,he,mul_one] using hh
  exact (H x).deriv.symm

lemma BurgSmooth.deriv {f : ℝ → ℝ} (hf : BurgSmooth f) : BurgSmooth (deriv f) :=
  ⟨fun n => ContDiff.deriv' (n:=(n:WithTop ℕ∞)) (by simpa using hf.1 (n+1)),
    burg_deriv_periodic ((hf.1 1).differentiable (by norm_num)) hf.2⟩

lemma BurgSmooth.continuous {f : ℝ → ℝ} (hf : BurgSmooth f) : Continuous f :=
  (hf.1 0).continuous

def weightB (k : ℤ) : ℝ := Real.sqrt |(k : ℝ)|
def weightedB (f : ℝ → ℝ) (k : ℤ) : ℂ := (weightB k : ℂ) * fc f k

lemma weightB_eq (k : ℤ) : |(k : ℝ)| ^ (1 / 2 : ℝ) = weightB k := by
  rw [weightB,Real.sqrt_eq_rpow]

lemma weightB_nonneg (k : ℤ) : 0 ≤ weightB k := Real.sqrt_nonneg _
lemma weightB_neg (k : ℤ) : weightB (-k)=weightB k := by simp [weightB]
lemma weightB_zero : weightB 0=0 := by simp [weightB]

lemma weightB_sq (k : ℤ) : weightB k ^ 2 = |(k : ℝ)| :=
  Real.sq_sqrt (abs_nonneg _)

lemma weightB_le (k : ℤ) : weightB k ≤ 1 + |(k : ℝ)| := by
  nlinarith [weightB_sq k, sq_nonneg (weightB k - 1)]

lemma fcB_decay {f : ℝ → ℝ} (hf : BurgSmooth f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℤ, k ≠ 0 → ‖fc f k‖ ≤ B / |(k:ℝ)|^3 := by
  let g := deriv (deriv (deriv f))
  have hg := hf.deriv.deriv.deriv.continuous
  let B := meanB (fun x => |g x|)
  have hB : 0 ≤ B := by
    unfold B meanB
    exact mul_nonneg (div_nonneg zero_le_one periodB_pos.le) (intervalIntegral.integral_nonneg periodB_pos.le (fun _ _ => abs_nonneg _))
  refine ⟨B,hB,?_⟩
  intro k hk
  have hF {h : ℝ → ℝ} (hh : BurgSmooth h) :
      fc (deriv h) k = ((k:ℂ)*Complex.I)*fc h k := by
    apply fcB_deriv (hh.1 1) _ hk
    simpa only [zero_add] using hh.2 0
  have hcast : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have he : fc g k = ((k:ℂ)*Complex.I)^3*fc f k := by
    unfold g
    rw [hF hf.deriv.deriv,hF hf.deriv,hF hf]
    ring
  have H := fcB_bound g hg k
  rw [he,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast] at H
  exact (le_div_iff₀ (pow_pos hcast _)).mpr (by simpa [mul_comm] using H)

set_option maxHeartbeats 600000 in
lemma burg_summable_int_sq {a : ℤ → ℝ} (hnn : ∀ k, 0 ≤ a k)
    (B : ℝ) (hD : ∀ k : ℤ, k ≠ 0 → a k ≤ B / |(k:ℝ)|^2) : Summable a := by
  have H : Summable (fun k : ℤ => B / (k:ℝ)^2) := by
    simpa only [div_eq_mul_inv,one_mul] using
      (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))).mul_left B
  have H0 : Summable (fun k : ℤ => if 0=k then a 0 else 0) := by
    apply summable_of_ne_finset_zero (s := ({0} : Finset ℤ))
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [Ne.symm hk]
  have HH : Summable (fun k : ℤ => B / (k:ℝ)^2 + (if 0=k then a 0 else 0)) := H.add H0
  apply HH.of_nonneg_of_le hnn
  intro k
  by_cases hk : k=0
  · subst k
    simp
  · simpa only [Pi.add_apply, if_neg (Ne.symm hk),add_zero,sq_abs] using hD k hk

lemma fcB_summable_weighted {f : ℝ → ℝ} (hf : BurgSmooth f) :
    Summable (fun k : ℤ => (1 + |(k:ℝ)|) * ‖fc f k‖) := by
  obtain ⟨B,hB,hD⟩ := fcB_decay hf
  apply burg_summable_int_sq (fun k => by positivity) (2*B)
  intro k hk
  have hpos : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have h₁ : 1 ≤ |(k:ℝ)| := by
    exact_mod_cast (show 1 ≤ |k| from (abs_pos.mpr hk : (0:ℤ) < |k|))
  calc
    _ ≤ (1+|(k:ℝ)|)*(B/|(k:ℝ)|^3) :=
      mul_le_mul_of_nonneg_left (hD k hk) (by positivity)
    _ ≤ (2*|(k:ℝ)|)*(B/|(k:ℝ)|^3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp [hpos.ne']

lemma weightedB_norm (f : ℝ → ℝ) (k : ℤ) :
    ‖weightedB f k‖ = weightB k * ‖fc f k‖ := by
  simp [weightedB,norm_mul,Complex.norm_real,abs_of_nonneg (weightB_nonneg k)]

lemma weightedB_summable {f : ℝ → ℝ} (hf : BurgSmooth f) :
    Summable (fun k : ℤ => ‖weightedB f k‖) := by
  apply (fcB_summable_weighted hf).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  rw [weightedB_norm]
  exact mul_le_mul_of_nonneg_right (weightB_le k) (norm_nonneg _)

end
end OpenProblems.QEDE013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Complex
open scoped Topology ComplexConjugate

noncomputable section

def seriesB (v : ℤ → ℂ) (x : ℝ) : ℂ := ∑' k : ℤ, v k * modeB k x
def Dburg (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Lam (1/2) (fun y => a y * Lam (1/2) f y) x

lemma seriesB_cont {v : ℤ → ℂ} (hv : Summable (fun k => ‖v k‖)) :
    Continuous (seriesB v) :=
  continuous_tsum (fun k => continuous_const.mul (modeB_cont k)) hv
    (by intro k x; simp [norm_mul,modeB_norm])

lemma seriesB_point_summable {v : ℤ → ℂ} (hv : Summable (fun k => ‖v k‖)) (x : ℝ) :
    Summable (fun k => v k * modeB k x) := by
  apply Summable.of_norm
  simpa [norm_mul,modeB_norm] using hv

lemma avgB_series {v : ℤ → ℂ} (hv : Summable (fun k => ‖v k‖))
    {f : ℝ → ℂ} (hf : Continuous f) :
    avgB (fun x => f x * seriesB v x) =
      ∑' k : ℤ, v k * avgB (fun x => f x * modeB k x) := by
  let μ := volume.restrict (Ioc 0 periodB)
  let F (k : ℤ) (x : ℝ) := v k * (f x * modeB k x)
  have hc : ∀ k, Continuous (F k) := fun k =>
    continuous_const.mul (hf.mul (modeB_cont k))
  have hi : ∀ k, Integrable (F k) μ := fun k =>
    ((hc k).intervalIntegrable 0 periodB).1
  have hn (k : ℤ) : (∫ x, ‖F k x‖ ∂μ) = ‖v k‖ * ∫ x, ‖f x‖ ∂μ := by
    simp [F, norm_mul, modeB_norm, MeasureTheory.integral_const_mul]
  have hs : Summable (fun k => ∫ x, ‖F k x‖ ∂μ) := by
    simp_rw [hn]
    exact hv.mul_right _
  have H := MeasureTheory.integral_tsum_of_summable_integral_norm hi hs
  have hx (x : ℝ) : f x * seriesB v x=∑' k, F k x := by
    rw [seriesB, ← (seriesB_point_summable hv x).tsum_mul_left (f x)]
    congr 1
    funext k
    unfold F
    ring
  simp_rw [hx]
  unfold avgB
  simp_rw [intervalIntegral.integral_of_le periodB_pos.le]
  change ((1/(periodB:ℂ)) * ∫ x, (∑' k, F k x) ∂μ) =
    ∑' k, v k * ((1/(periodB:ℂ))* ∫ x, f x*modeB k x ∂μ)
  rw [←H]
  have hA : Summable (fun k => ∫ x, F k x ∂μ) :=
    (MeasureTheory.hasSum_integral_of_summable_integral_norm hi hs).summable
  rw [←hA.tsum_mul_left]
  congr 1
  funext k
  dsimp only [F]
  rw [MeasureTheory.integral_const_mul]
  ring

lemma seriesB_real {v : ℤ → ℂ} (hv : Summable (fun k => ‖v k‖))
    (hconj : ∀ k, conj (v k)=v (-k)) (x : ℝ) :
    (↑((seriesB v x).re) : ℂ)=seriesB v x := by
  have H : conj (seriesB v x)=seriesB v x := by
    unfold seriesB
    have hmap := (RCLike.conjLIE.toLinearIsometry.toContinuousLinearMap).map_tsum
      (seriesB_point_summable hv x)
    change conj (∑' k, v k*modeB k x)=(∑' k, conj (v k*modeB k x)) at hmap
    rw [hmap]
    simp_rw [map_mul,hconj,modeB_neg]
    exact Equiv.tsum_eq (Equiv.neg ℤ) (fun k : ℤ => v k*modeB k x)
  apply Complex.ext
  · simp
  · have H' := congrArg Complex.im H
    simp only [Complex.conj_im] at H'
    simpa using (show 0 = (seriesB v x).im by linarith)

lemma lamB_eq (f : ℝ → ℝ) (x : ℝ) :
    Lam (1/2) f x=(seriesB (weightedB f) x).re := by
  unfold Lam seriesB weightedB modeB
  simp only [weightB_eq]

lemma lamB_complex {f : ℝ → ℝ} (hc : Continuous f)
    (hs : Summable (fun k => ‖weightedB f k‖)) (x : ℝ) :
    (Lam (1/2) f x : ℂ) = seriesB (weightedB f) x := by
  rw [lamB_eq]
  apply seriesB_real hs
  intro k
  simp [weightedB,fcB_conj f hc,weightB_neg]

lemma lamB_cont {f : ℝ → ℝ} (hs : Summable (fun k => ‖weightedB f k‖)) :
    Continuous (Lam (1/2) f) := by
  change Continuous (fun x => Lam (1/2) f x)
  simp_rw [lamB_eq]
  exact Complex.continuous_re.comp (seriesB_cont hs)

lemma avgB_mode_mul (k l : ℤ) :
    avgB (fun x => modeB k x * modeB l x)=if k+l=0 then 1 else 0 := by
  simp_rw [←modeB_add, avgB_mode]

lemma fcB_lam {f : ℝ → ℝ} (hc : Continuous f)
    (hs : Summable (fun k => ‖weightedB f k‖)) (j : ℤ) :
    fc (Lam (1/2) f) j=weightedB f j := by
  rw [fcB_eq]
  simp_rw [lamB_complex hc hs, mul_comm (seriesB _ _) (modeB _ _)]
  rw [avgB_series hs (modeB_cont _)]
  simp_rw [avgB_mode_mul,neg_add_eq_zero]
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    simp [Ne.symm hk]

lemma meanB_lam_pair {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hs : Summable (fun k => ‖weightedB g k‖)) :
    meanB (fun x => f x*Lam (1/2) g x) =
      (∑' k, weightedB g k*fc f (-k)).re := by
  have hc : Continuous (fun x => f x * Lam (1/2) g x) := hf.mul (lamB_cont hs)
  rw [←meanB_re (fun x => f x*Lam (1/2) g x) hc]
  simp only [Complex.ofReal_mul,lamB_complex hg hs]
  have hfc : Continuous (fun x => (f x:ℂ)) := Complex.continuous_ofReal.comp hf
  rw [avgB_series hs hfc]
  simp only [fcB_eq,neg_neg]

lemma meanB_lam_symm {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hsf : Summable (fun k => ‖weightedB f k‖))
    (hsg : Summable (fun k => ‖weightedB g k‖)) :
    meanB (fun x => f x*Lam (1/2) g x) =
      meanB (fun x => g x*Lam (1/2) f x) := by
  rw [meanB_lam_pair hf hg hsg,meanB_lam_pair hg hf hsf]
  congr 1
  rw [←(Equiv.tsum_eq (Equiv.neg ℤ) (fun k => weightedB g k*fc f (-k)))]
  congr 1
  funext k
  simp only [Equiv.neg_apply,weightedB,weightB_neg,neg_neg]
  ring

end
end OpenProblems.QEDE013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Complex
open scoped Topology ComplexConjugate

noncomputable section

lemma avgB_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avgB (fun x => f x-g x)=avgB f-avgB g := by
  unfold avgB
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

lemma avgB_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avgB (fun x => f x+g x)=avgB f+avgB g := by
  unfold avgB
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

lemma fcB_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    fc (fun x => f x-g x) k = fc f k-fc g k := by
  simp_rw [fcB_eq,Complex.ofReal_sub,sub_mul]
  exact avgB_sub ((Complex.continuous_ofReal.comp hf).mul (modeB_cont _))
    ((Complex.continuous_ofReal.comp hg).mul (modeB_cont _))

lemma fcB_constmul (r : ℝ) (f : ℝ → ℝ) (k : ℤ) :
    fc (fun x => r*f x) k=(r:ℂ)*fc f k := by
  simp_rw [fcB_eq,Complex.ofReal_mul,mul_assoc]
  exact avgB_const_mul _ _

lemma lamB_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hs : Summable (fun k => ‖weightedB f k‖))
    (ht : Summable (fun k => ‖weightedB g k‖)) :
    Lam (1/2) (fun x => f x-g x)=fun x => Lam (1/2) f x-Lam (1/2) g x := by
  funext x
  simp_rw [lamB_eq,seriesB,weightedB,fcB_sub hf hg,mul_sub,sub_mul]
  change (∑' (k : ℤ), (weightedB f k*modeB k x-weightedB g k*modeB k x)).re =
    (∑' (k : ℤ), weightedB f k*modeB k x).re-(∑' (k : ℤ), weightedB g k*modeB k x).re
  rw [(seriesB_point_summable hs x).tsum_sub (seriesB_point_summable ht x)]
  rfl

lemma fcB_cos {f : ℝ → ℝ} (hf : Continuous f) (k : ℤ) :
    fc (fun x => Real.cos x*f x) k = (fc f (k-1)+fc f (k+1))/2 := by
  have H (x : ℝ) : (Real.cos x : ℂ)=(modeB 1 x + modeB (-1) x)/2 := by
    rw [Complex.ofReal_cos,Complex.cos]
    simp [modeB,mul_comm]
  have He : (fun x => (↑(Real.cos x*f x):ℂ)*modeB (-k) x) =
      fun x => (1/2:ℂ)*((f x:ℂ)*modeB (-(k-1)) x+(f x:ℂ)*modeB (-(k+1)) x) := by
    funext x
    rw [Complex.ofReal_mul,H,show -(k-1)=1+(-k) by omega,show -(k+1)=(-1)+(-k) by omega,
      modeB_add,modeB_add]
    ring
  simp_rw [fcB_eq]
  rw [He,avgB_const_mul,avgB_add]
  · ring
  · exact (Complex.continuous_ofReal.comp hf).mul (modeB_cont _)
  · exact (Complex.continuous_ofReal.comp hf).mul (modeB_cont _)

lemma aB_cont : Continuous a := continuous_const.sub Real.continuous_cos
lemma aB_nonneg (x : ℝ) : 0 ≤ a x := sub_nonneg.mpr (Real.cos_le_one x)

lemma fcB_a {f : ℝ → ℝ} (hf : Continuous f) (k : ℤ) :
    fc (fun x => a x*f x) k = fc f k-(fc f (k-1)+fc f (k+1))/2 := by
  simp only [a,sub_mul,one_mul]
  have hC : Continuous (fun x => Real.cos x*f x) := Real.continuous_cos.mul hf
  rw [fcB_sub hf hC,fcB_cos hf]

lemma aB_lam_weight {f : ℝ → ℝ} (hf : BurgSmooth f) (k : ℤ) :
    weightedB (fun x => a x*Lam (1/2) f x) k =
     (weightB k:ℂ)*(weightedB f k-(weightedB f (k-1)+weightedB f (k+1))/2) := by
  change (weightB k:ℂ)*fc (fun x => a x*Lam (1/2) f x) k = _
  rw [fcB_a (lamB_cont (weightedB_summable hf)),
    fcB_lam hf.continuous (weightedB_summable hf),
    fcB_lam hf.continuous (weightedB_summable hf),
    fcB_lam hf.continuous (weightedB_summable hf)]

lemma weightB_prod_le (k l : ℤ) (h : |(k:ℝ)| ≤ |(l:ℝ)|+1) :
    weightB k*weightB l ≤ 1+|(l:ℝ)| := by
  nlinarith [weightB_sq k,weightB_sq l,sq_nonneg (weightB k-weightB l)]

lemma aB_lam_summable {f : ℝ → ℝ} (hf : BurgSmooth f) :
    Summable (fun k => ‖weightedB (fun x => a x*Lam (1/2) f x) k‖) := by
  let v (k : ℤ) := (1+|(k:ℝ)|)*‖fc f k‖
  have hv : Summable v := fcB_summable_weighted hf
  have hm : Summable (fun k : ℤ => v (k-1)) := by
    have h := (Equiv.addRight (-1:ℤ)).summable_iff.mpr hv
    change Summable (fun k : ℤ => v (k+(-1))) at h
    simpa only [sub_eq_add_neg] using h
  have hp : Summable (fun k : ℤ => v (k+1)) :=
    (Equiv.addRight (1:ℤ)).summable_iff.mpr hv
  refine (hv.add (hm.add hp)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  rw [aB_lam_weight hf,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weightB_nonneg k)]
  calc
    _ ≤ weightB k * (‖weightedB f k‖ + (‖weightedB f (k-1)‖+‖weightedB f (k+1)‖)) := by
      apply mul_le_mul_of_nonneg_left _ (weightB_nonneg k)
      refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
      calc
        _ = ‖weightedB f (k-1)+weightedB f (k+1)‖ / 2 := by norm_num [norm_div]
        _ ≤ ‖weightedB f (k-1)+weightedB f (k+1)‖ :=
          (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ)≤2))
        _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      simp only [weightedB_norm, mul_add, ←mul_assoc, v, Pi.add_apply]
      gcongr
      · exact weightB_prod_le k k (by linarith)
      · apply weightB_prod_le
        have h := abs_add_le ((k:ℝ)-1) 1
        norm_num at h
        push_cast
        linarith
      · apply weightB_prod_le
        have h := abs_add_le ((k:ℝ)+1) (-1)
        norm_num at h
        push_cast
        linarith

lemma Dburg_cont {f : ℝ → ℝ} (hf : BurgSmooth f) : Continuous (Dburg f) :=
    lamB_cont (aB_lam_summable hf)

lemma meanB_D_nonneg {f : ℝ → ℝ} (hf : BurgSmooth f) :
    0 ≤ meanB (fun x => f x*Dburg f x) := by
  have hc := lamB_cont (weightedB_summable hf)
  unfold Dburg
  have ha : Continuous (fun x => a x*Lam (1/2) f x) := aB_cont.mul hc
  rw [meanB_lam_symm hf.continuous ha
    (weightedB_summable hf) (aB_lam_summable hf)]
  unfold meanB
  apply mul_nonneg (div_nonneg zero_le_one periodB_pos.le)
  apply intervalIntegral.integral_nonneg periodB_pos.le
  intro x _
  rw [show (a x*Lam (1/2) f x)*Lam (1/2) f x=a x*(Lam (1/2) f x)^2 by ring]
  exact mul_nonneg (aB_nonneg x) (sq_nonneg _)

lemma BurgSmooth.sub {f g : ℝ → ℝ} (hf : BurgSmooth f) (hg : BurgSmooth g) :
    BurgSmooth (fun x => f x-g x) :=
  ⟨fun n => (hf.1 n).sub (hg.1 n), fun x => by dsimp only; rw [hf.2 x,hg.2 x]⟩

lemma Dburg_sub {f g : ℝ → ℝ} (hf : BurgSmooth f) (hg : BurgSmooth g) :
    Dburg (fun x => f x-g x)=fun x => Dburg f x-Dburg g x := by
  unfold Dburg
  rw [lamB_sub hf.continuous hg.continuous (weightedB_summable hf) (weightedB_summable hg)]
  simp_rw [mul_sub]
  exact lamB_sub (aB_cont.mul (lamB_cont (weightedB_summable hf)))
    (aB_cont.mul (lamB_cont (weightedB_summable hg)))
    (aB_lam_summable hf) (aB_lam_summable hg)

end
end OpenProblems.QEDE013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Complex
open scoped Topology ComplexConjugate

noncomputable section

def reflectB (f : ℝ → ℝ) (x : ℝ) : ℝ := -f (periodB-x)

lemma modeB_reflect (k : ℤ) (x : ℝ) :
    modeB k (periodB-x)=modeB (-k) x := by
  calc
    _ = modeB k periodB * modeB (-k) x := by
      unfold modeB
      rw [←Complex.exp_add]
      push_cast
      congr 1
      ring
    _ = _ := by rw [modeB_at_period,one_mul]

lemma avgB_reflect (f : ℝ → ℂ) :
    avgB (fun x => f (periodB-x))=avgB f := by
  unfold avgB
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=periodB) (f:=f) periodB
  simpa only [sub_self,sub_zero] using congrArg (fun z : ℂ => (1/(periodB:ℂ))*z) h

lemma fcB_reflect (f : ℝ → ℝ) (k : ℤ) :
    fc (reflectB f) k = -fc f (-k) := by
  rw [fcB_eq,fcB_eq]
  have H (x : ℝ) : (reflectB f x:ℂ)*modeB (-k) x =
      (-1:ℂ)*((f (periodB-x):ℂ)*modeB (-(-k)) (periodB-x)) := by
    simp [reflectB,modeB_reflect]
  simp_rw [H,neg_neg]
  rw [avgB_const_mul,avgB_reflect (fun x => (f x:ℂ)*modeB k x),neg_one_mul]

lemma weightB_reflect (f : ℝ → ℝ) (k : ℤ) :
    weightedB (reflectB f) k = -weightedB f (-k) := by
  simp [weightedB,fcB_reflect,weightB_neg]

lemma lamB_reflect (f : ℝ → ℝ) :
    Lam (1/2) (reflectB f)=reflectB (Lam (1/2) f) := by
  funext x
  simp only [lamB_eq,reflectB,seriesB,modeB_reflect]
  simp_rw [weightB_reflect,neg_mul]
  rw [tsum_neg,Complex.neg_re]
  congr 2
  have h := Equiv.tsum_eq (Equiv.neg ℤ) (fun k : ℤ => weightedB f k*modeB (-k) x)
  change (∑' k : ℤ, weightedB f (-k)*modeB (-(-k)) x) = ∑' k : ℤ, weightedB f k*modeB (-k) x at h
  simpa only [neg_neg] using h

lemma aB_reflect (x : ℝ) : a (periodB-x)=a x := by
  simp [a,periodB,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]

lemma Dburg_reflect (f : ℝ → ℝ) :
    Dburg (reflectB f)=reflectB (Dburg f) := by
  have H : (fun y => a y*Lam (1/2) (reflectB f) y) =
      reflectB (fun y => a y*Lam (1/2) f y) := by
    funext x
    rw [lamB_reflect]
    change a x * (-Lam (1/2) f (periodB-x)) =
      -(a (periodB-x)*Lam (1/2) f (periodB-x))
    rw [aB_reflect]
    ring
  unfold Dburg
  rw [H,lamB_reflect]

lemma burg_reflect_smooth {f : ℝ → ℝ} (hf : BurgSmooth f) :
    BurgSmooth (reflectB f) := by
  refine ⟨fun n => ((hf.1 n).comp (contDiff_const.sub contDiff_id)).neg,?_⟩
  intro x
  unfold reflectB
  rw [show periodB-(x+periodB)=(periodB-x)-periodB by ring,hf.2.sub_eq]

end
end OpenProblems.QEDE013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Complex
open scoped Topology ComplexConjugate

noncomputable section

def rampB (x : ℝ) : ℝ := Real.pi-x

lemma rampB_cont : Continuous rampB := continuous_const.sub continuous_id

lemma rampB_bound {x : ℝ} (hx : x∈Icc 0 periodB) : |rampB x| ≤ Real.pi := by
  apply abs_le.mpr
  unfold rampB periodB at *
  constructor <;> linarith [hx.1,hx.2]

lemma fcB_const (s : ℝ) (k : ℤ) :
    fc (fun _ => s) k = if k=0 then (s:ℂ) else 0 := by
  rw [fcB_eq,avgB_const_mul,avgB_mode]
  by_cases hk : k=0 <;> simp [hk]

lemma rampB_fc {k : ℤ} (hk : k ≠ 0) : fc rampB k = -Complex.I/(k:ℂ) := by
  let f : ℝ → ℂ := fun x => (rampB x:ℂ)
  have hf (x : ℝ) : HasDerivAt f (-1:ℂ) x := by
    have H : HasDerivAt rampB (-1:ℝ) x := by
      exact (hasDerivAt_id x).const_sub Real.pi
    have J := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x H
    change HasDerivAt f ((-1:ℝ):ℂ) x at J
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using J
  have E := fourierCoeffOn_of_hasDerivAt (f := f) (f' := fun _ => (-1:ℂ))
    periodB_pos hk (fun x _ => hf x) (continuous_const.intervalIntegrable 0 periodB)
  have hC : fourierCoeffOn periodB_pos (fun _ => (-1:ℂ)) k=0 := by
    rw [←show fc (fun _ => (-1:ℝ)) k = fourierCoeffOn periodB_pos (fun _ => (-1:ℂ)) k by
      simpa using fcB_on (fun _ => (-1:ℝ)) k,fcB_const,if_neg hk]
  have h0 : fourier (-k) ((0:ℝ) : AddCircle (periodB-0)) = 1 := by
    rw [AddCircle.coe_zero,fourier_eval_zero]
  have hE : f periodB - f 0 = -(periodB:ℂ) := by
    unfold f rampB periodB
    push_cast
    ring
  rw [←fcB_on rampB k] at E
  rw [hC,h0,hE,mul_zero,sub_zero,one_mul] at E
  rw [E]
  have hkC : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  unfold periodB
  push_cast
  field_simp [Real.pi_ne_zero,Complex.I_ne_zero,hkC]
  rw [Complex.I_sq]
  ring

lemma rampB_weight_zero : weightedB rampB 0=0 := by
  simp [weightedB,weightB_zero]

lemma weightB_pos_int {k : ℤ} (hk : k≠0) : 0 < weightB k :=
  Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hk))

lemma weighted_rampB_pos {k : ℤ} (hk : 0 < k) :
    weightedB rampB k = -Complex.I / (weightB k:ℂ) := by
  unfold weightedB
  rw [rampB_fc hk.ne']
  have hn : (0:ℝ) < k := by exact_mod_cast hk
  have E : (weightB k:ℂ)^2=(k:ℂ) := by
    exact_mod_cast ((weightB_sq k).trans (abs_of_pos hn))
  have H : (weightB k:ℂ)≠0 := by exact_mod_cast (weightB_pos_int hk.ne').ne'
  rw [←E]
  field_simp [H]

lemma weighted_rampB_neg (k : ℤ) :
    weightedB rampB (-k) = -weightedB rampB k := by
  by_cases hk : k=0
  · subst k
    simp [rampB_weight_zero]
  · simp [weightedB,weightB_neg,rampB_fc hk,rampB_fc (neg_ne_zero.mpr hk),div_neg]

lemma weighted_rampB_bound (k : ℤ) : ‖weightedB rampB k‖ ≤ 1 := by
  by_cases hz : k=0
  · simp [hz,rampB_weight_zero]
  have hpos : 0 < weightB k := weightB_pos_int hz
  have h₁ : 1 ≤ |(k:ℝ)| := by
    have h : (0:ℤ) < |k| := abs_pos.mpr hz
    exact_mod_cast (show (1:ℤ) ≤ |k| by omega)
  have hge : 1 ≤ weightB k := by
    nlinarith [weightB_sq k,sq_nonneg (weightB k - 1)]
  have hp (j : ℤ) (hj : 0 < j) : ‖weightedB rampB j‖ = 1/weightB j := by
    rw [weighted_rampB_pos hj,norm_div,norm_neg,Complex.norm_I,Complex.norm_real,
      Real.norm_of_nonneg (weightB_nonneg j)]
  rcases lt_or_gt_of_ne hz with hk|hk
  · have H := hp (-k) (by omega)
    rw [weighted_rampB_neg,norm_neg,weightB_neg] at H
    rw [H]
    exact (div_le_iff₀ hpos).mpr (by simpa using hge)
  · rw [hp k hk]
    exact (div_le_iff₀ hpos).mpr (by simpa using hge)

def rampDualB (k : ℤ) : ℂ :=
  (weightB k:ℂ)*(weightedB rampB k-(weightedB rampB (k-1)+weightedB rampB (k+1))/2)

lemma rampDualB_neg (k : ℤ) : rampDualB (-k) = -rampDualB k := by
  unfold rampDualB
  rw [weightB_neg,show -k-1=-(k+1) by omega, show -k+1=-(k-1) by omega]
  simp_rw [weighted_rampB_neg]
  ring

lemma weightedB_ramp_mode (k : ℤ) (hk : 0 < k) :
    weightedB rampB k = (-Complex.I)*(1/(weightB k):ℝ) := by
  rw [weighted_rampB_pos hk]
  push_cast
  ring

lemma rampDualB_pos_form {k : ℤ} (hk : 2 ≤ k) :
    ‖rampDualB k‖ = |1-((weightB k)/(weightB (k-1))+(weightB k)/(weightB (k+1)))/2| := by
  have H (j : ℤ) (hj : 0 < j) := weightedB_ramp_mode j hj
  unfold rampDualB
  rw [H k (by omega), H (k-1) (by omega), H (k+1) (by omega)]
  have hkW := (weightB_pos_int (show k≠0 by omega)).ne'
  have E : (weightB k:ℂ)*((-I)*↑(1 / weightB k)-((-I)*↑(1 / weightB (k-1))+(-I)*↑(1 / weightB (k+1)))/2) =
      (-I)*(↑(1-((weightB k)/(weightB (k-1))+(weightB k)/(weightB (k+1)))/2):ℂ) := by
    push_cast
    have hh : (weightB k:ℂ) ≠ 0 := by exact_mod_cast hkW
    field_simp [hh]
    ring
  rw [E,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

end
end OpenProblems.QEDE013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Complex
open scoped Topology ComplexConjugate

noncomputable section

lemma burg_inverse_root_error {t y : ℝ} (ht : |t| ≤ 1/2) (hy : 0 < y)
    (hy₂ : y^2=1+t) : |1/y-1+t/2| ≤ 2*t^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hyl : 1/2 ≤ y := by nlinarith
  have hyu : y ≤ 2 := by nlinarith
  have hsum : 0 < y+1 := by linarith
  have hc : 0 < 2*y*(y+1)^2 := by positivity
  have hcoef : 0 ≤ (y+2)/(2*y*(y+1)^2) := by positivity
  have hd : (y+2)/(2*y*(y+1)^2) ≤ 2 := by
    apply (div_le_iff₀ hc).mpr
    have H₁ : 1 ≤ 2*y := by linarith
    have H₂ : 2 ≤ (y+1)^2 := by nlinarith
    have H₃ : 2 ≤ 2*y*(y+1)^2 := by
      exact (by nlinarith : 2 ≤ 1*(y+1)^2).trans
        (mul_le_mul_of_nonneg_right H₁ (sq_nonneg _))
    linarith
  have E : 1/y-1+t/2=t^2*((y+2)/(2*y*(y+1)^2)) := by
    rw [show t=y^2-1 by linarith]
    field_simp [hy.ne',hsum.ne']
    <;> ring
  rw [E,abs_of_nonneg (mul_nonneg (sq_nonneg _) hcoef),mul_comm]
  exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

lemma rampDualB_decay_pos {k : ℤ} (hk : 2 ≤ k) :
    ‖rampDualB k‖ ≤ 2/(k:ℝ)^2 := by
  let d := (k:ℝ)
  let t := 1/d
  let a := weightB k
  let y := weightB (k-1)/a
  let z := weightB (k+1)/a
  have hd : 2 ≤ d := by
    change (2:ℝ) ≤ (k:ℝ)
    exact_mod_cast hk
  have hd0 : 0 < d := by linarith
  have ha : 0 < a := weightB_pos_int (by omega)
  have hy : 0 < y := div_pos (weightB_pos_int (by omega)) ha
  have hz : 0 < z := div_pos (weightB_pos_int (by omega)) ha
  have hsq (j : ℤ) (hj : 0 ≤ j) : weightB j ^ 2 = (j:ℝ) :=
    (weightB_sq j).trans (abs_of_nonneg (by exact_mod_cast hj))
  have hA : a^2=d := hsq k (by omega)
  have hYs : y^2=1-t := by
    unfold y t
    rw [div_pow,hsq (k-1) (by omega),hA]
    push_cast
    change (d-1)/d=1-1/d
    field_simp [hd0.ne']
    <;> ring
  have hZs : z^2=1+t := by
    unfold z t
    rw [div_pow,hsq (k+1) (by omega),hA]
    push_cast
    change (d+1)/d=1+1/d
    field_simp [hd0.ne']
    <;> ring
  have ht0 : 0 ≤ t := div_nonneg zero_le_one hd0.le
  have ht : |t| ≤ 1/2 := by
    rw [abs_of_nonneg ht0]
    exact (div_le_iff₀ hd0).mpr (by linarith)
  have hY := burg_inverse_root_error (t:=-t) (by rwa [abs_neg]) hy
    (by simpa only [sub_eq_add_neg] using hYs)
  have hZ := burg_inverse_root_error ht hz hZs
  have h0 := rampDualB_pos_form hk
  have he : ‖rampDualB k‖ = |1-(1/y+1/z)/2| := by
    rw [h0]
    unfold y z
    congr 1
    rw [one_div_div,one_div_div]
  rw [he]
  have h := abs_add_le (1/y-1+(-t)/2) (1/z-1+t/2)
  have hrewrite : |1-(1/y+1/z)/2| = |(1/y-1+(-t)/2)+(1/z-1+t/2)|/2 := by
    calc
      _ = abs (-(((1/y-1+(-t)/2)+(1/z-1+t/2))/2)) := by congr 1; ring
      _ = _ := by rw [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [hrewrite]
  have Hz' := hZ
  rw [neg_sq] at hY
  calc
    _ ≤ 2*t^2 := by linarith
    _ = _ := by unfold t; ring

lemma rampDualB_summable : Summable (fun k : ℤ => ‖rampDualB k‖) := by
  let C := 2+‖rampDualB 1‖
  apply burg_summable_int_sq (fun k => norm_nonneg _) C
  have hpos (k : ℤ) (hk : 0<k) : ‖rampDualB k‖ ≤ C/|(k:ℝ)|^2 := by
    have hn : (0:ℝ)<k := by exact_mod_cast hk
    rw [abs_of_pos hn]
    by_cases h : k=1
    · subst k
      norm_num [C]
    · refine (rampDualB_decay_pos (by omega : 2≤k)).trans ?_
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      dsimp [C]; linarith [norm_nonneg (rampDualB 1)]
  intro k hk
  rcases lt_or_gt_of_ne hk with hn|hn
  · have H := hpos (-k) (by omega)
    simpa only [rampDualB_neg,norm_neg,Int.cast_neg,abs_neg] using H
  · exact hpos k hn

lemma ramp_pair_algebra {u v : ℤ → ℂ} (hu : Summable (fun k => ‖u k‖))
    (hv : ∀ k, ‖v k‖ ≤ 1) :
    (∑' k, (u k-(u (k-1)+u (k+1))/2)*v (-k)) =
    ∑' k, u k*(v (-k)-(v (-k-1)+v (-k+1))/2) := by
  have hs (a b : ℤ) : Summable (fun k : ℤ => u (k+a)*v (-k+b)) := by
    apply Summable.of_norm
    apply ((Equiv.addRight a).summable_iff.mpr hu).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hv _)
  have H0 : Summable (fun k : ℤ => u k*v (-k)) := by simpa using hs 0 0
  have Hm : Summable (fun k : ℤ => u (k-1)*v (-k)) := by simpa [sub_eq_add_neg] using hs (-1) 0
  have Hp : Summable (fun k : ℤ => u (k+1)*v (-k)) := by simpa using hs 1 0
  have Vm : Summable (fun k : ℤ => u k*v (-k-1)) := by simpa [sub_eq_add_neg] using hs 0 (-1)
  have Vp : Summable (fun k : ℤ => u k*v (-k+1)) := by simpa using hs 0 1
  have hA : (∑' k : ℤ, u (k-1)*v (-k)) = ∑' k : ℤ, u k*v (-k-1) := by
    rw [← Equiv.tsum_eq (Equiv.addRight (1:ℤ)) (fun k => u (k-1)*v (-k))]
    congr 1
    funext k
    change u ((k+1)-1)*v (-(k+1)) = u k*v (-k-1)
    congr 1 <;> congr 1 <;> omega
  have hB : (∑' k : ℤ, u (k+1)*v (-k)) = ∑' k : ℤ, u k*v (-k+1) := by
    rw [← Equiv.tsum_eq (Equiv.addRight (-1:ℤ)) (fun k => u (k+1)*v (-k))]
    congr 1
    funext k
    change u ((k+(-1))+1)*v (-(k+(-1))) = u k*v (-k+1)
    congr 1 <;> congr 1 <;> omega
  have hId : ∀ a b c e : ℂ, (a-(b+c)/2)*e = a*e-(b*e+c*e)*(1/2) := by
    intro a b c e; ring
  have hId' : ∀ a b c e : ℂ, a*(e-(b+c)/2) = a*e-(a*b+a*c)*(1/2) := by
    intro a b c e; ring
  simp_rw [hId,hId']
  rw [H0.tsum_sub ((Hm.add Hp).mul_right _),H0.tsum_sub ((Vm.add Vp).mul_right _),
    (Hm.add Hp).tsum_mul_right,(Vm.add Vp).tsum_mul_right,
    Hm.tsum_add Hp,Vm.tsum_add Vp,hA,hB]

lemma meanB_ramp_D {f : ℝ → ℝ} (hf : BurgSmooth f) :
    meanB (fun x => rampB x*Dburg f x) =
      (∑' k, fc f k*rampDualB (-k)).re := by
  unfold Dburg
  have ha : Continuous (fun x => a x*Lam (1/2) f x) :=
    aB_cont.mul (lamB_cont (weightedB_summable hf))
  rw [meanB_lam_pair rampB_cont ha (aB_lam_summable hf)]
  congr 1
  simp_rw [aB_lam_weight hf]
  have hL : (fun k : ℤ => (weightB k:ℂ)*(weightedB f k-(weightedB f (k-1)+weightedB f (k+1))/2)
      *fc rampB (-k)) = fun k => (weightedB f k-(weightedB f (k-1)+weightedB f (k+1))/2)
      *weightedB rampB (-k) := by
    funext k
    unfold weightedB
    rw [weightB_neg]
    ring
  rw [hL,ramp_pair_algebra (weightedB_summable hf) weighted_rampB_bound]
  congr 1
  funext k
  unfold rampDualB weightedB
  rw [weightB_neg]
  ring

def burgDampC : ℝ := ∑' k : ℤ, ‖rampDualB k‖

lemma burgDampC_nonneg : 0 ≤ burgDampC := tsum_nonneg (fun _ => norm_nonneg _)

lemma meanB_ramp_D_bound {f : ℝ → ℝ} (hf : BurgSmooth f) :
    |meanB (fun x => rampB x*Dburg f x)| ≤ burgDampC*meanB (fun x => |f x|) := by
  rw [meanB_ramp_D hf]
  have hs : Summable (fun k : ℤ => ‖rampDualB (-k)‖) :=
    (Equiv.neg ℤ).summable_iff.mpr rampDualB_summable
  have ht : Summable (fun k : ℤ => ‖rampDualB (-k)‖*meanB (fun x => |f x|)) := hs.mul_right _
  have hle (k : ℤ) : ‖fc f k*rampDualB (-k)‖ ≤ ‖rampDualB (-k)‖*meanB (fun x => |f x|) := by
    rw [norm_mul, mul_comm (‖fc f k‖)]
    exact mul_le_mul_of_nonneg_left (fcB_bound f hf.continuous k) (norm_nonneg _)
  have hu := ht.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc
    _ ≤ ‖∑' k, fc f k*rampDualB (-k)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' k, ‖fc f k*rampDualB (-k)‖ := norm_tsum_le_tsum_norm hu
    _ ≤ ∑' k, ‖rampDualB (-k)‖*meanB (fun x => |f x|) := hu.tsum_le_tsum hle ht
    _ = _ := by
      rw [hs.tsum_mul_right]
      congr 1
      exact Equiv.tsum_eq (Equiv.neg ℤ) (fun k : ℤ => ‖rampDualB k‖)

end
end OpenProblems.QEDE013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Filter
open scoped Topology

noncomputable section

def halfPlaneB : Set (ℝ × ℝ) := Ici 0 ×ˢ univ
def openPlaneB : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ

lemma openPlaneB_open : IsOpen openPlaneB := isOpen_Ioi.prod isOpen_univ
lemma openPlaneB_sub : openPlaneB ⊆ halfPlaneB := by
  intro p hp
  exact ⟨(show 0<p.1 from hp.1).le,mem_univ p.2⟩

lemma burg_time_slice_cont {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F halfPlaneB)
    {t : ℝ} (ht : 0 ≤ t) : Continuous (fun x => F (t,x)) := by
  rw [←continuousOn_univ]
  exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun x _ => ⟨ht,mem_univ x⟩)

lemma burg_space_slice_cd {F : ℝ × ℝ → ℝ} {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ n F halfPlaneB) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ n (fun x => F (t,x)) := by
  rw [←contDiffOn_univ]
  exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨ht,mem_univ x⟩)

lemma burg_mean_cont {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F halfPlaneB) :
    ContinuousOn (fun t => meanB (fun x => F (t,x))) (Ici 0) := by
  intro t ht
  let μ := volume.restrict (Ioc 0 periodB)
  let K := Icc 0 (t+1) ×ˢ Icc 0 periodB
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ halfPlaneB := fun p hp => ⟨hp.1.1,mem_univ p.2⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hF.mono hsub)
  have he₀ : ∀ᶠ s in 𝓝[Ici 0] t, 0 ≤ s := self_mem_nhdsWithin
  have he₁ : ∀ᶠ s in 𝓝[Ici 0] t, s < t+1 :=
    (nhdsWithin_le_nhds : 𝓝[Ici 0] t ≤ 𝓝 t) (Iio_mem_nhds (show t<t+1 by linarith))
  have he : ∀ᶠ s in 𝓝[Ici 0] t, s ∈ Icc 0 (t+1) :=
    (he₀.and he₁).mono (fun s hs => ⟨hs.1,hs.2.le⟩)
  have hm : ∀ᶠ s in 𝓝[Ici 0] t, AEStronglyMeasurable (fun x => F (s,x)) μ :=
    he.mono (fun _ hs => (burg_time_slice_cont hF hs.1).aestronglyMeasurable)
  have ha : ∀ᵐ x ∂μ, x ∈ Ioc 0 periodB :=
    ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᶠ s in 𝓝[Ici 0] t, ∀ᵐ x ∂μ, ‖F (s,x)‖ ≤ C :=
    he.mono (fun s hs => ha.mono (fun x hx => hC (s,x) ⟨hs, ⟨hx.1.le,hx.2⟩⟩))
  have hl : ∀ᵐ x ∂μ, Tendsto (fun s => F (s,x)) (𝓝[Ici 0] t) (𝓝 (F (t,x))) := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    have hx : ContinuousOn (fun s : ℝ => F (s,x)) (Ici 0) :=
      hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs,mem_univ x⟩)
    exact hx t ht
  have H := MeasureTheory.tendsto_integral_filter_of_norm_le_const hm ⟨C,hb⟩ hl
  unfold ContinuousWithinAt meanB
  simp_rw [intervalIntegral.integral_of_le periodB_pos.le]
  exact tendsto_const_nhds.mul H

def burg_dt (F : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  fderiv ℝ F (t,x) (1,0)

lemma burg_has_time_deriv {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F halfPlaneB) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => F (s,x)) (burg_dt F t x) t := by
  have hp : (t,x) ∈ openPlaneB := ⟨ht,mem_univ x⟩
  have hD := ((hF.mono openPlaneB_sub).contDiffAt (openPlaneB_open.mem_nhds hp)).differentiableAt
    (by norm_num)
  exact hD.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

lemma burg_dt_cont {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F halfPlaneB) :
    ContinuousOn (fun p : ℝ × ℝ => burg_dt F p.1 p.2) openPlaneB := by
  unfold burg_dt
  exact ((hF.mono openPlaneB_sub).continuousOn_fderiv_of_isOpen openPlaneB_open le_rfl).clm_apply
    continuousOn_const

set_option maxHeartbeats 1500000 in
lemma burg_mean_deriv {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F halfPlaneB)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => meanB (fun x => F (s,x)))
      (meanB (burg_dt F t)) t := by
  let μ := volume.restrict (Ioc 0 periodB)
  let W := Icc (t/2) (t+1)
  have hw : ∀ᶠ s in 𝓝 t, s∈W :=
    Icc_mem_nhds (show t/2<t by linarith) (show t<t+1 by linarith)
  have hW (s : ℝ) (hs : s∈W) : 0<s := by
    have H : t/2 ≤ s := hs.1
    linarith
  let K := W ×ˢ Icc 0 periodB
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ openPlaneB := fun p hp => ⟨hW p.1 hp.1,mem_univ p.2⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ((burg_dt_cont hF).mono hsub)
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => F (s,x)) μ :=
    hw.mono (fun s hs => (burg_time_slice_cont hF.continuousOn (hW s hs).le).aestronglyMeasurable)
  have hi : Integrable (fun x => F (t,x)) μ :=
    ((burg_time_slice_cont hF.continuousOn ht.le).intervalIntegrable 0 periodB).1
  have hd : Continuous (burg_dt F t) := by
    rw [←continuousOn_univ]
    exact (burg_dt_cont hF).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht,mem_univ x⟩)
  have ha : ∀ᵐ x ∂μ, x ∈ Ioc 0 periodB :=
    ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᵐ x ∂μ, ∀ s ∈ W, ‖burg_dt F s x‖ ≤ C :=
    ha.mono (fun x hx s hs => hC (s,x) ⟨hs,⟨hx.1.le,hx.2⟩⟩)
  have hf : ∀ᵐ x ∂μ, ∀ s ∈ W, HasDerivAt (fun u => F (u,x)) (burg_dt F s x) s :=
    Filter.Eventually.of_forall (fun x s hs => burg_has_time_deriv hF (hW s hs) x)
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hw hm hi
    hd.aestronglyMeasurable hb (integrable_const C) hf).2
  unfold meanB
  simp_rw [intervalIntegral.integral_of_le periodB_pos.le]
  exact H.const_mul (1/periodB)

end
end OpenProblems.QEDE013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Filter
open scoped Topology

noncomputable section

lemma meanB_const (b : ℝ) : meanB (fun _ => b)=b := by
  unfold meanB
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [periodB_pos.ne']

lemma meanB_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    meanB (fun x => f x+g x)=meanB f+meanB g := by
  unfold meanB
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

lemma meanB_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    meanB (fun x => f x-g x)=meanB f-meanB g := by
  unfold meanB
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

lemma meanB_mul (c : ℝ) (f : ℝ → ℝ) :
    meanB (fun x => c*f x)=c*meanB f := by
  unfold meanB
  rw [intervalIntegral.integral_const_mul]
  ring

lemma meanB_nonneg {f : ℝ → ℝ} (hf : ∀ x∈Icc 0 periodB, 0 ≤ f x) : 0 ≤ meanB f :=
  mul_nonneg (div_nonneg zero_le_one periodB_pos.le)
    (intervalIntegral.integral_nonneg periodB_pos.le hf)

lemma meanB_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x∈Icc 0 periodB,f x ≤ g x) : meanB f ≤ meanB g := by
  have H := meanB_nonneg (f := fun x => g x-f x) (fun x hx => sub_nonneg.mpr (h x hx))
  rw [meanB_sub hg hf] at H
  exact sub_nonneg.mp H

lemma meanB_deriv_integral {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    meanB (deriv f)=(1/periodB)*(f periodB-f 0) := by
  unfold meanB
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hf.differentiable (by norm_num) x).hasDerivAt)
    (hf.continuous_deriv_one.intervalIntegrable 0 periodB)]

lemma meanB_from_deriv {f g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x, HasDerivAt f (g x) x) :
    meanB g=(1/periodB)*(f periodB-f 0) := by
  unfold meanB
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => h x) (hg.intervalIntegrable 0 periodB)]

def squareMeanB (f : ℝ → ℝ) : ℝ := meanB (fun x => f x ^ 2)
def squareTimeB (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := squareMeanB (u t)

lemma squareMeanB_nonneg (f : ℝ → ℝ) : 0 ≤ squareMeanB f :=
  meanB_nonneg (fun _ _ => sq_nonneg _)

lemma BurgSmooth.transport_integral {f : ℝ → ℝ} (h : BurgSmooth f) :
    meanB (fun x => f x*(f x*_root_.deriv f x))=0 := by
  have H (x : ℝ) : HasDerivAt (fun y => (f y)^3/3) (f x*(f x*_root_.deriv f x)) x := by
    convert (((h.1 1).differentiable (by norm_num) x).hasDerivAt.pow 3).div_const 3 using 1 <;>
      first | rfl | ring | (funext y; ring)
  have hc : Continuous (fun x => f x*(f x*_root_.deriv f x)) :=
    h.continuous.mul (h.continuous.mul h.deriv.continuous)
  rw [meanB_from_deriv hc H]
  have hp := h.2 0
  simp only [zero_add] at hp
  rw [hp,sub_self,mul_zero]

def BurgEvol (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ n : ℕ, ContDiffOn ℝ n (fun p : ℝ×ℝ => u p.1 p.2) halfPlaneB) ∧
  (∀ t : ℝ, 0 ≤ t → Function.Periodic (u t) periodB) ∧
  ∀ t : ℝ, 0 < t → ∀ x : ℝ,
    deriv (fun s => u s x) t+u t x*deriv (u t) x+Dburg (u t) x=0

lemma BurgEvol.smooth_slice {u : ℝ → ℝ → ℝ} (hu : BurgEvol u) {t : ℝ} (ht:0≤t) :
    BurgSmooth (u t) :=
  ⟨fun n => burg_space_slice_cd (hu.1 n) ht,hu.2.1 t ht⟩

lemma BurgEvol.time_deriv {u : ℝ → ℝ → ℝ} (hu : BurgEvol u) {t : ℝ}
    (ht:0<t) (x : ℝ) :
    HasDerivAt (fun s => u s x) (-(u t x*deriv (u t) x+Dburg (u t) x)) t := by
  have h := burg_has_time_deriv (hu.1 1) ht x
  have H := hu.2.2 t ht x
  rw [h.deriv] at H
  convert h using 1
  linarith

lemma squareTimeB_cont {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun p : ℝ×ℝ => u p.1 p.2) halfPlaneB) :
    ContinuousOn (squareTimeB u) (Ici 0) :=
  burg_mean_cont (hu.pow 2)

lemma squareTimeB_deriv {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => u p.1 p.2) halfPlaneB)
    {t : ℝ} (ht : 0<t) {v : ℝ → ℝ}
    (hv : ∀ x, HasDerivAt (fun s => u s x) (v x) t) :
    HasDerivAt (squareTimeB u) (meanB (fun x => 2*u t x*v x)) t := by
  have H := burg_mean_deriv (hu.pow 2) ht
  have he (x : ℝ) : burg_dt (fun p : ℝ×ℝ => (u p.1 p.2)^2) t x = 2*u t x*v x := by
    have H₁ := burg_has_time_deriv (hu.pow 2) ht x
    have H₂ := (hv x).pow 2
    exact H₁.deriv.symm.trans (H₂.deriv.trans (by ring))
  change HasDerivAt (fun s => meanB (fun x => (u s x)^2)) _ t
  rw [funext he] at H
  exact H

lemma BurgEvol.energy_decay {u : ℝ → ℝ → ℝ} (hu : BurgEvol u) :
    AntitoneOn (squareTimeB u) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (squareTimeB_cont (hu.1 0).continuousOn) ?_ ?_
  · intro t ht
    have hp : 0<t := by simpa [interior_Ici] using ht
    exact (squareTimeB_deriv (hu.1 1) hp (hu.time_deriv hp)).differentiableAt.differentiableWithinAt
  intro t ht
  have hpos : 0<t := by simpa [interior_Ici] using ht
  have hs := hu.smooth_slice hpos.le
  rw [(squareTimeB_deriv (hu.1 1) hpos (hu.time_deriv hpos)).deriv]
  have he : (fun x => 2*u t x* -(u t x*deriv (u t) x+Dburg (u t) x)) =
      fun x => (-2:ℝ)*(u t x*(u t x*deriv (u t) x)+u t x*Dburg (u t) x) := by
    funext x; ring
  have hf : Continuous (fun x => u t x*(u t x*deriv (u t) x)) :=
    hs.continuous.mul (hs.continuous.mul hs.deriv.continuous)
  have hg : Continuous (fun x => u t x*Dburg (u t) x) :=
    hs.continuous.mul (Dburg_cont hs)
  rw [he,meanB_mul,meanB_add hf hg,hs.transport_integral,zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (meanB_D_nonneg hs)

end
end OpenProblems.QEDE013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Filter
open scoped Topology

noncomputable section

lemma BurgEvol.reflect {u : ℝ → ℝ → ℝ} (hu : BurgEvol u) :
    BurgEvol (fun t => reflectB (u t)) := by
  refine ⟨?_,fun t ht => (burg_reflect_smooth (hu.smooth_slice ht)).2,?_⟩
  · intro n
    have hc : ContDiff ℝ n (fun p : ℝ×ℝ => (p.1,periodB-p.2)) :=
      contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
    exact ((hu.1 n).comp hc.contDiffOn (fun p hp => ⟨hp.1,mem_univ _⟩)).neg
  · intro t ht x
    have h := hu.time_deriv ht (periodB-x)
    have hdt : deriv (fun s => reflectB (u s) x) t = -deriv (fun s => u s (periodB-x)) t := by
      exact h.neg.deriv.trans (congrArg Neg.neg h.deriv).symm
    have hdx : deriv (reflectB (u t)) x=deriv (u t) (periodB-x) := by
      have hd := ((hu.smooth_slice ht.le).1 1).differentiable (by norm_num) (periodB-x)
      have hdX : HasDerivAt (fun x => periodB-x) (-1) x := by
        exact (hasDerivAt_id x).const_sub periodB
      have H := (hd.hasDerivAt.comp x hdX).neg
      change HasDerivAt (reflectB (u t)) _ x at H
      simpa only [mul_neg, mul_one,neg_neg] using H.deriv
    rw [hdt,hdx,Dburg_reflect]
    unfold reflectB
    linarith [hu.2.2 t ht (periodB-x)]

lemma halfPlaneB_unique : UniqueDiffOn ℝ halfPlaneB :=
  (uniqueDiffOn_Ici (0:ℝ)).prod uniqueDiffOn_univ

lemma burg_deriv_bound {u : ℝ → ℝ → ℝ} (hu : BurgEvol u) (T : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t∈Ioc 0 T, ∀ x∈Icc 0 periodB, |deriv (u t) x|≤C := by
  let F : ℝ×ℝ → ℝ := fun p => u p.1 p.2
  let X (p : ℝ×ℝ) := fderivWithin ℝ F halfPlaneB p (0,1)
  have hc : ContinuousOn X halfPlaneB :=
    ((hu.1 1).continuousOn_fderivWithin halfPlaneB_unique le_rfl).clm_apply continuousOn_const
  have K : IsCompact (Icc 0 T ×ˢ Icc 0 periodB) := isCompact_Icc.prod isCompact_Icc
  have hsub : (Icc 0 T ×ˢ Icc 0 periodB : Set (ℝ×ℝ)) ⊆ halfPlaneB :=
    fun p hp => ⟨hp.1.1,mem_univ _⟩
  obtain ⟨C,hC⟩ := K.exists_bound_of_continuousOn (hc.mono hsub)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t ht x hx
  have hpos : 0<t := ht.1
  have hpoint : (t,x) ∈ openPlaneB := ⟨hpos,mem_univ x⟩
  have hp := ((hu.1 1).mono openPlaneB_sub).contDiffAt (openPlaneB_open.mem_nhds hpoint)
  have hd : DifferentiableAt ℝ F (t,x) := hp.differentiableAt (by norm_num)
  have hsl : HasDerivAt (u t) (fderiv ℝ F (t,x) (0,1)) x :=
    hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  rw [hsl.deriv, ←fderivWithin_eq_fderiv (halfPlaneB_unique _ (openPlaneB_sub hpoint)) hd]
  exact (hC (t,x) ⟨⟨hpos.le,ht.2⟩,hx⟩).trans (le_max_left _ _)

lemma mean_transport_difference {f g : ℝ → ℝ} (hf : BurgSmooth f) (hg : BurgSmooth g) :
    meanB (fun x => (f x-g x)*(f x*deriv f x-g x*deriv g x)) =
    meanB (fun x => (deriv f x-(1/2:ℝ)*deriv g x)*(f x-g x)^2) := by
  let w : ℝ → ℝ := fun x => f x-g x
  have hw : BurgSmooth w := hf.sub hg
  have hD (x : ℝ) : HasDerivAt (fun y => g y*(w y)^2)
      (deriv g x*(w x)^2 + 2*g x*w x*(deriv f x-deriv g x)) x := by
    have df := ((hf.1 1).differentiable (by norm_num) x).hasDerivAt
    have dg := ((hg.1 1).differentiable (by norm_num) x).hasDerivAt
    convert dg.mul ((df.sub dg).pow 2) using 1 <;>
      first | rfl | (simp only [w,Pi.sub_apply,Pi.pow_apply]; ring) | (funext y; ring)
  have he (x : ℝ) : (f x-g x)*(f x*deriv f x-g x*deriv g x) =
    (deriv f x-(1/2:ℝ)*deriv g x)*(w x)^2+
      (1/2:ℝ)*(deriv g x*(w x)^2+2*g x*w x*(deriv f x-deriv g x)) := by
    unfold w
    ring
  have hDcont : Continuous (fun x => deriv g x*(w x)^2+2*g x*w x*(deriv f x-deriv g x)) := by
    exact (hg.deriv.continuous.mul (hw.continuous.pow 2)).add
      (((continuous_const.mul hg.continuous).mul hw.continuous).mul
        (hf.deriv.continuous.sub hg.deriv.continuous))
  have hcoeff : Continuous (fun x => deriv f x - (1/2:ℝ)*deriv g x) :=
    hf.deriv.continuous.sub (continuous_const.mul hg.deriv.continuous)
  simp_rw [he]
  have hm₁ : Continuous (fun x => (deriv f x-(1/2:ℝ)*deriv g x)*(w x)^2) :=
    hcoeff.mul (hw.continuous.pow 2)
  have hm₂ : Continuous (fun x => (1/2:ℝ)*(deriv g x*(w x)^2 +
      2*g x*w x*(deriv f x-deriv g x))) := continuous_const.mul hDcont
  rw [meanB_add hm₁ hm₂,meanB_mul,meanB_from_deriv hDcont hD]
  have hg0 : g periodB=g 0 := by simpa only [zero_add] using hg.2 0
  have hw0 : w periodB=w 0 := by simpa only [zero_add] using hw.2 0
  rw [hg0,hw0,sub_self,mul_zero,mul_zero,add_zero]

lemma BurgEvol.unique_at {u v : ℝ → ℝ → ℝ} (hu : BurgEvol u) (hv : BurgEvol v)
    (h0 : u 0=v 0) {T : ℝ} (hT : 0≤T) {x : ℝ} (hx : x∈Icc 0 periodB) :
    u T x=v T x := by
  let w (t x : ℝ) := u t x-v t x
  let E := squareTimeB w
  have hw (n : ℕ) : ContDiffOn ℝ n (fun p : ℝ×ℝ => w p.1 p.2) halfPlaneB :=
    (hu.1 n).sub (hv.1 n)
  have hE : ContinuousOn E (Ici 0) := squareTimeB_cont (hw 0).continuousOn
  have hE0 : E 0=0 := by simp [E,squareTimeB,squareMeanB,meanB,w,h0]
  obtain ⟨C,hC0,hC⟩ := burg_deriv_bound hu T
  obtain ⟨D,hD0,hD⟩ := burg_deriv_bound hv T
  let K := 2*C+D
  have hdiff {t : ℝ} (ht : t∈Ioc 0 T) : HasDerivAt E
      ((-2:ℝ)*(meanB (fun x => (deriv (u t) x-(1/2:ℝ)*deriv (v t) x)*(w t x)^2)+
        meanB (fun x => w t x*Dburg (w t) x))) t := by
    have hpos : 0<t := ht.1
    have H (x : ℝ) : HasDerivAt (fun s => w s x)
        (-(u t x*deriv (u t) x-v t x*deriv (v t) x+Dburg (w t) x)) t := by
      have h := (hu.time_deriv hpos x).sub (hv.time_deriv hpos x)
      rw [show Dburg (w t) x=Dburg (u t) x-Dburg (v t) x by
        exact congrFun (Dburg_sub (hu.smooth_slice hpos.le) (hv.smooth_slice hpos.le)) x]
      convert h using 1 <;> first | rfl | ring | (funext y; ring)
    have a := hu.smooth_slice hpos.le
    have b := hv.smooth_slice hpos.le
    have c := a.sub b
    have he : (fun x => 2*w t x * -(u t x*deriv (u t) x-v t x*deriv (v t) x+Dburg (w t) x)) =
        fun x => (-2:ℝ)*(w t x*(u t x*deriv (u t) x-v t x*deriv (v t) x)+w t x*Dburg (w t) x) := by
      funext x; ring
    have h := squareTimeB_deriv (hw 1) hpos H
    have hT₁ : Continuous (fun x => w t x*(u t x*deriv (u t) x-v t x*deriv (v t) x)) :=
      c.continuous.mul ((a.continuous.mul a.deriv.continuous).sub (b.continuous.mul b.deriv.continuous))
    have hT₂ : Continuous (fun x => w t x*Dburg (w t) x) :=
      c.continuous.mul (Dburg_cont c)
    rw [he,meanB_mul,meanB_add hT₁ hT₂] at h
    change HasDerivAt E ((-2:ℝ)*(
      meanB (fun x => (u t x-v t x)*(u t x*deriv (u t) x-v t x*deriv (v t) x)) +
        meanB (fun x => w t x*Dburg (w t) x))) t at h
    rw [mean_transport_difference a b] at h
    exact h
  have hbound {t : ℝ} (ht : t∈Ioc 0 T) : deriv E t ≤ K*E t := by
    have h := (hdiff ht).deriv
    have wC := (hu.smooth_slice ht.1.le).sub (hv.smooth_slice ht.1.le)
    have hn := meanB_D_nonneg wC
    have H := meanB_mono
      ((continuous_const.mul ((hu.smooth_slice ht.1.le).deriv.continuous.sub
        (continuous_const.mul (hv.smooth_slice ht.1.le).deriv.continuous))).mul (wC.continuous.pow 2))
      (continuous_const.mul (wC.continuous.pow 2)) (f := fun x =>
        (-2:ℝ)*(deriv (u t) x-(1/2:ℝ)*deriv (v t) x)*(w t x)^2) (g := fun x => K*(w t x)^2)
      (fun x hx' => by
        have h1 := hC t ht x hx'
        have h2 := hD t ht x hx'
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        unfold K
        linarith [neg_abs_le (deriv (u t) x),le_abs_self (deriv (v t) x)])
    have HH : meanB (fun x => (-2:ℝ)*(deriv (u t) x-(1/2:ℝ)*deriv (v t) x)*(w t x)^2) =
        (-2:ℝ)*meanB (fun x => (deriv (u t) x-(1/2:ℝ)*deriv (v t) x)*(w t x)^2) := by
      simp only [mul_assoc,meanB_mul]
    rw [HH,meanB_mul] at H
    rw [h]
    change (-2:ℝ)*(_+_) ≤ K*meanB (fun x => (w t x)^2)
    linarith
  let F (t : ℝ) := Real.exp (-K*t)*E t
  have hF : ContinuousOn F (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE).mono
      (fun _ hx' => hx'.1)
  have hanti : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF ?_ ?_
    · intro t ht
      have ht' : t∈Ioo 0 T := by simpa [interior_Icc] using ht
      have ha := hdiff (show t∈Ioc 0 T from ⟨ht'.1,ht'.2.le⟩)
      exact ((((hasDerivAt_id t).const_mul (-K)).exp).mul ha).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : t∈Ioo 0 T := by simpa [interior_Icc] using ht
    have ha := hdiff (show t∈Ioc 0 T from ⟨ht'.1,ht'.2.le⟩)
    have hb := (((hasDerivAt_id t).const_mul (-K)).exp).mul ha
    change HasDerivAt F _ t at hb
    rw [hb.deriv]
    have hh := hbound (show t∈Ioc 0 T from ⟨ht'.1,ht'.2.le⟩)
    rw [ha.deriv] at hh
    have hh' := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-K*t)).le (sub_nonpos.mpr hh)
    simp only [id_eq,mul_one]
    convert hh' using 1 <;> first | rfl | ring
  have hle := hanti (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT⟩)
    (show T∈Icc 0 T from ⟨hT,le_rfl⟩) hT
  have hzero : E T=0 := by
    have HP : 0 < Real.exp (-K*T) := Real.exp_pos _
    change Real.exp (-K*T)*E T ≤ Real.exp (-K*0)*E 0 at hle
    rw [hE0,mul_zero] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle HP) (squareMeanB_nonneg _)
  by_contra he
  have hpositive : 0 < ∫ y in (0:ℝ)..periodB, (w T y)^2 :=
    intervalIntegral.integral_pos periodB_pos
      (((hu.smooth_slice hT).sub (hv.smooth_slice hT)).continuous.pow 2).continuousOn
      (fun _ _ => sq_nonneg _) ⟨x,hx,sq_pos_of_ne_zero (sub_ne_zero.mpr he)⟩
  have : 0 < E T := mul_pos (div_pos zero_lt_one periodB_pos) hpositive
  linarith

end
end OpenProblems.QEDE013

namespace OpenProblems.QEDE013

open MeasureTheory Set intervalIntegral Filter
open scoped Topology

noncomputable section

def momentB (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  meanB (fun x => -u t x*rampB x)

lemma mean_ramp_sin : meanB (fun x => rampB x*Real.sin x) = 1 := by
  have H (x : ℝ) : HasDerivAt (fun y => -rampB y*Real.cos y)
      (Real.cos x+rampB x*Real.sin x) x := by
    have hr : HasDerivAt rampB (-1:ℝ) x := by
      exact (hasDerivAt_id x).const_sub Real.pi
    convert hr.neg.mul (Real.hasDerivAt_cos x) using 1 <;>
      first | rfl | (simp only [Pi.neg_apply]; ring) | (funext y; ring)
  have hsc : Continuous (fun x => rampB x*Real.sin x) := rampB_cont.mul Real.continuous_sin
  have hsum : Continuous (fun x => Real.cos x+rampB x*Real.sin x) :=
    Real.continuous_cos.add hsc
  have hm := meanB_from_deriv hsum H
  have hc := meanB_from_deriv Real.continuous_cos Real.hasDerivAt_sin
  rw [meanB_add Real.continuous_cos hsc,hc] at hm
  simp only [periodB,Real.sin_two_pi,Real.sin_zero,sub_zero,mul_zero,zero_add,
    rampB,Real.cos_two_pi,Real.cos_zero,mul_one] at hm
  unfold rampB
  rw [hm]
  field_simp [Real.pi_ne_zero]
  <;> ring

lemma meanB_abs_bound {f : ℝ → ℝ} (hf : Continuous f) {A : ℝ}
    (hA : 0<A) (hE : squareMeanB f ≤ A^2) :
    meanB (fun x => |f x|) ≤ A := by
  have hs : 0 ≤ meanB (fun x => (|f x|-A)^2) := meanB_nonneg (fun _ _ => sq_nonneg _)
  have he : (fun x => (|f x|-A)^2) =
      fun x => (f x)^2-(2*A)*|f x|+A^2 := by funext x; rw [sub_sq, sq_abs]; ring
  have hsq : Continuous (fun x => (f x)^2) := hf.pow 2
  have hab : Continuous (fun x => (2*A)*|f x|) := continuous_const.mul hf.abs
  have hd : Continuous (fun x => (f x)^2-(2*A)*|f x|) := hsq.sub hab
  rw [he,meanB_add hd (continuous_const (y:=A^2)),
    meanB_sub hsq hab,meanB_mul,meanB_const] at hs
  change meanB (fun x => f x ^ 2) ≤ A^2 at hE
  have k : (2*A)*meanB (fun x => |f x|) ≤ (2*A)*A := by linarith
  exact le_of_mul_le_mul_left k (by linarith)

lemma meanB_ramp_cauchy {f : ℝ → ℝ} (hf : Continuous f) :
    (meanB (fun x => -f x*rampB x))^2 ≤ Real.pi^2*squareMeanB f := by
  let M := meanB (fun x => -f x*rampB x)
  let c := M/Real.pi
  have hc := Real.pi_ne_zero
  have hs : 0 ≤ meanB (fun x => (Real.pi*f x+c*rampB x)^2) :=
    meanB_nonneg (fun _ _ => sq_nonneg _)
  have he : (fun x => (Real.pi*f x+c*rampB x)^2) =
    fun x => Real.pi^2*(f x)^2+(-2*M)*(-f x*rampB x)+c^2*(rampB x)^2 := by
    funext x
    unfold c
    field_simp [hc]
    ring
  have h₁ : Continuous (fun x => Real.pi^2*(f x)^2) := continuous_const.mul (hf.pow 2)
  have h₂ : Continuous (fun x => (-2*M)*(-f x*rampB x)) :=
    continuous_const.mul (hf.neg.mul rampB_cont)
  have h₃ : Continuous (fun x => c^2*(rampB x)^2) := continuous_const.mul (rampB_cont.pow 2)
  have h₁₂ : Continuous (fun x => Real.pi^2*(f x)^2+(-2*M)*(-f x*rampB x)) := h₁.add h₂
  rw [he,meanB_add h₁₂ h₃,meanB_add h₁ h₂,meanB_mul,meanB_mul,meanB_mul] at hs
  have hr₂ : Continuous (fun x => (rampB x)^2) := rampB_cont.pow 2
  have H := meanB_mono hr₂ (continuous_const (y:=Real.pi^2))
    (fun x hx => sq_le_sq.mpr ((rampB_bound hx).trans_eq (abs_of_pos Real.pi_pos).symm))
  rw [meanB_const] at H
  have hj := mul_le_mul_of_nonneg_left H (sq_nonneg c)
  have hk : c^2*Real.pi^2=M^2 := by unfold c; field_simp [hc]
  rw [hk] at hj
  change 0 ≤ Real.pi^2*squareMeanB f+(-2*M)*M+c^2*meanB (fun x => (rampB x)^2) at hs
  change M^2 ≤ Real.pi^2*squareMeanB f
  nlinarith only [hs,hj]

lemma meanB_ramp_transport {f : ℝ → ℝ} (hf : BurgSmooth f)
    (h0 : f 0=0) (hB : f periodB=0) :
    meanB (fun x => rampB x*(f x*deriv f x))=(1/2:ℝ)*squareMeanB f := by
  have H (x : ℝ) : HasDerivAt (fun y => rampB y*(f y)^2)
      (-(f x)^2+2*rampB x*(f x*deriv f x)) x := by
    have hr : HasDerivAt rampB (-1:ℝ) x := by
      exact (hasDerivAt_id x).const_sub Real.pi
    convert hr.mul (((hf.1 1).differentiable (by norm_num) x).hasDerivAt.pow 2) using 1 <;>
      first | rfl | (simp only [Pi.pow_apply]; ring) | (funext y; ring)
  have hc : Continuous (fun x => rampB x*(f x*deriv f x)) :=
    rampB_cont.mul (hf.continuous.mul hf.deriv.continuous)
  have h₁ : Continuous (fun x => -(f x)^2) := (hf.continuous.pow 2).neg
  have h₂ : Continuous (fun x => 2*rampB x*(f x*deriv f x)) := by
    exact (continuous_const.mul rampB_cont).mul (hf.continuous.mul hf.deriv.continuous)
  have hsum : Continuous (fun x => -(f x)^2+2*rampB x*(f x*deriv f x)) := h₁.add h₂
  have H' := meanB_from_deriv hsum H
  rw [meanB_add h₁ h₂] at H'
  simp only [mul_assoc] at H'
  rw [meanB_mul,h0,hB] at H'
  have hn : meanB (fun x => -(f x)^2) = (-1:ℝ)*squareMeanB f := by
    simpa [squareMeanB] using meanB_mul (-1:ℝ) (fun x => f x^2)
  rw [hn] at H'
  norm_num at H'
  linarith

lemma momentB_cont {u : ℝ → ℝ → ℝ} (hu : BurgEvol u) : ContinuousOn (momentB u) (Ici 0) :=
  burg_mean_cont (((hu.1 0).continuousOn).neg.mul
    (rampB_cont.comp continuous_snd).continuousOn)

lemma momentB_deriv {u : ℝ → ℝ → ℝ} (hu : BurgEvol u) {t : ℝ} (ht:0<t)
    (h0 : u t 0=0) (hB : u t periodB=0) :
    HasDerivAt (momentB u)
      ((1/2:ℝ)*squareTimeB u t+meanB (fun x => rampB x*Dburg (u t) x)) t := by
  let U : ℝ×ℝ → ℝ := fun p => -u p.1 p.2*rampB p.2
  have hR : ContDiff ℝ 1 rampB := contDiff_const.sub contDiff_id
  have hU : ContDiffOn ℝ 1 U halfPlaneB :=
    (hu.1 1).neg.mul (hR.comp contDiff_snd).contDiffOn
  have h := burg_mean_deriv hU ht
  have he (x : ℝ) : burg_dt U t x =
      rampB x*(u t x*deriv (u t) x)+rampB x*Dburg (u t) x := by
    have H₁ := burg_has_time_deriv hU ht x
    have H₂ := (hu.time_deriv ht x).neg.mul_const (rampB x)
    exact H₁.deriv.symm.trans (H₂.deriv.trans (by ring))
  have hs := hu.smooth_slice ht.le
  have h₁ : Continuous (fun x => rampB x*(u t x*deriv (u t) x)) :=
    rampB_cont.mul (hs.continuous.mul hs.deriv.continuous)
  have h₂ : Continuous (fun x => rampB x*Dburg (u t) x) :=
    rampB_cont.mul (Dburg_cont hs)
  rw [funext he,meanB_add h₁ h₂,meanB_ramp_transport hs h0 hB] at h
  exact h

theorem _root_.solution : ¬ Claim := by
  intro H
  let C := burgDampC
  let A := 2*Real.pi^2*(C+2)+1
  have hC : 0≤C := burgDampC_nonneg
  have hA : 1≤A := by
    unfold A
    have := mul_nonneg (by positivity : 0 ≤ 2*Real.pi^2) (by linarith : 0≤C+2)
    linarith
  have hA0 : 0<A := by linarith
  let u₀ (x : ℝ) := -A*Real.sin x
  have hcd (n : ℕ) : ContDiff ℝ n u₀ := contDiff_const.mul Real.contDiff_sin
  have hp (x : ℝ) : u₀ (x+2*Real.pi)=u₀ x := by simp [u₀,Real.sin_add_two_pi]
  obtain ⟨u,hS,hP,hinit,hEq⟩ := H u₀ hcd hp
  have hu : BurgEvol u := ⟨hS,hP,hEq⟩
  have horig : (fun t => reflectB (u t)) 0 = u 0 := by
    change reflectB (u 0)=u 0
    rw [hinit]
    funext x
    simp [reflectB,u₀,periodB,Real.sin_sub,Real.sin_two_pi,Real.cos_two_pi]
  have hzero (t : ℝ) (ht : 0≤t) : u t 0=0 ∧ u t periodB=0 := by
    have ho := hu.unique_at hu.reflect horig.symm ht (show (0:ℝ)∈Icc 0 periodB from
      ⟨le_rfl,periodB_pos.le⟩)
    have hP0 : u t periodB=u t 0 := by simpa only [zero_add] using hu.2.1 t ht 0
    change u t 0 = -u t (periodB-0) at ho
    rw [sub_zero,hP0] at ho
    exact ⟨by linarith,by linarith⟩
  have hE (t : ℝ) (ht:0≤t) : squareTimeB u t ≤ A^2 := by
    have he := hu.energy_decay (show (0:ℝ)∈Ici 0 from self_mem_Ici) ht ht
    have hE0 : squareTimeB u 0 ≤ A^2 := by
      unfold squareTimeB squareMeanB
      rw [hinit]
      apply (meanB_mono ((hcd 0).continuous.pow 2) continuous_const ?_).trans_eq
        (meanB_const (A^2))
      intro x _
      change (-A*Real.sin x)^2 ≤ A^2
      rw [mul_pow,neg_sq]
      have hsin : Real.sin x ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]
      exact (mul_le_mul_of_nonneg_left hsin (sq_nonneg A)).trans_eq (mul_one _)
    exact he.trans hE0
  let M := momentB u
  have hM0 : M 0=A := by
    change meanB (fun x => -u 0 x*rampB x)=A
    rw [hinit]
    have hfun : (fun x => -u₀ x*rampB x) = fun x => A*(rampB x*Real.sin x) := by
      funext x; unfold u₀; ring
    rw [hfun,meanB_mul,mean_ramp_sin,mul_one]
  have hMc : ContinuousOn M (Ici 0) := momentB_cont hu
  have hmd (t : ℝ) (ht:0<t) := momentB_deriv hu ht (hzero t ht.le).1 (hzero t ht.le).2
  have hineq (t : ℝ) (ht:0<t) :
      M t^2/(2*Real.pi^2)-C*A ≤ deriv M t := by
    have hs := hu.smooth_slice ht.le
    have hb := meanB_ramp_D_bound hs
    have hab := meanB_abs_bound hs.continuous hA0 (hE t ht.le)
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hab hC)
    have HC := meanB_ramp_cauchy hs.continuous
    change M t^2 ≤ Real.pi^2*squareTimeB u t at HC
    have hp : 0 < 2*Real.pi^2 := by positivity
    have hd : M t^2/(2*Real.pi^2) ≤ (1/2:ℝ)*squareTimeB u t :=
      (div_le_iff₀ hp).mpr (by nlinarith only [HC])
    have hn := (neg_abs_le (meanB (fun x => rampB x*Dburg (u t) x)))
    rw [(hmd t ht).deriv]
    linarith
  have hmargin : 1 ≤ A^2/(2*Real.pi^2)-C*A := by
    have hp : 0 < 2*Real.pi^2 := by positivity
    have hEq : A^2/(2*Real.pi^2)-C*A = A*(2+1/(2*Real.pi^2)) := by
      unfold A
      field_simp [Real.pi_ne_zero]
      ring
    rw [hEq]
    have hv : 0 ≤ 1/(2*Real.pi^2) := (div_pos zero_lt_one hp).le
    nlinarith
  let q := A/Real.pi^2
  have hcomp (t : ℝ) (ht:0<t) : 1+q*(M t-A) ≤ deriv M t := by
    have Hp : 0 < 2*Real.pi^2 := by positivity
    have hm : (1+q*(M t-A)) ≤ M t^2/(2*Real.pi^2)-C*A := by
      have hsq := sq_nonneg (M t-A)
      have e : M t^2/(2*Real.pi^2)-C*A-(1+q*(M t-A)) =
          ((M t-A)^2)/(2*Real.pi^2)+(A^2/(2*Real.pi^2)-C*A-1) := by
        unfold q
        field_simp [Real.pi_ne_zero]
        ring
      have he := add_nonneg (div_nonneg hsq Hp.le) (sub_nonneg.mpr hmargin)
      linarith
    exact hm.trans (hineq t ht)
  let N (t : ℝ) := Real.exp (-q*t)*(M t-A)
  have hNc : ContinuousOn N (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hMc.sub continuousOn_const)
  have hN : MonotoneOn N (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hNc ?_ ?_
    · intro t ht
      have hp : 0<t := by simpa [interior_Ici] using ht
      have h := (((hasDerivAt_id t).const_mul (-q)).exp).mul ((hmd t hp).sub_const A)
      exact h.differentiableAt.differentiableWithinAt
    intro t ht
    have hp : 0<t := by simpa [interior_Ici] using ht
    have hMd : HasDerivAt M (deriv M t) t := by
      exact (hmd t hp).differentiableAt.hasDerivAt
    have HN := (((hasDerivAt_id t).const_mul (-q)).exp).mul (hMd.sub_const A)
    change HasDerivAt N _ t at HN
    rw [HN.deriv]
    have HH : 0 ≤ (Real.exp (-q*t))*(deriv M t-q*(M t-A)) :=
      mul_nonneg (Real.exp_pos _).le (by linarith [hcomp t hp])
    simp only [id_eq,mul_one]
    convert HH using 1 <;> first | rfl | ring
  have hMA (t : ℝ) (ht:0≤t) : A ≤ M t := by
    have HN := hN (show (0:ℝ)∈Ici 0 from self_mem_Ici) ht ht
    change Real.exp (-q*0)*(M 0-A) ≤ Real.exp (-q*t)*(M t-A) at HN
    rw [hM0,sub_self,mul_zero] at HN
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right HN (Real.exp_pos _))
  have hg : MonotoneOn (fun t => M t-t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hMc.sub continuous_id.continuousOn) ?_ ?_
    · intro t ht
      have hp : 0<t := by simpa [interior_Ici] using ht
      exact ((hmd t hp).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
    intro t ht
    have hp : 0<t := by simpa [interior_Ici] using ht
    have hMd : HasDerivAt M (deriv M t) t := by
      exact (hmd t hp).differentiableAt.hasDerivAt
    have J := hMd.sub (hasDerivAt_id t)
    change HasDerivAt (fun s => M s-s) (deriv M t-1) t at J
    rw [J.deriv]
    have htm := hMA t hp.le
    have hq : 0≤q := div_nonneg hA0.le (sq_nonneg _)
    have H₁ := mul_nonneg hq (sub_nonneg.mpr htm)
    linarith [hcomp t hp]
  let T := (Real.pi+1)*A+1
  have hT : 0≤T := by unfold T; positivity
  have hLower := hg (show (0:ℝ)∈Ici 0 from self_mem_Ici) hT hT
  change M 0-0 ≤ M T-T at hLower
  rw [hM0,sub_zero] at hLower
  have hsq := meanB_ramp_cauchy (hu.smooth_slice hT).continuous
  change M T^2 ≤ Real.pi^2*squareTimeB u T at hsq
  have hUp := hsq.trans (mul_le_mul_of_nonneg_left (hE T hT) (sq_nonneg (Real.pi)))
  have he : |M T| ≤ Real.pi*A := by
    have hPA : 0 ≤ Real.pi*A := mul_nonneg Real.pi_pos.le hA0.le
    exact (sq_le_sq.mp (by simpa only [mul_pow] using hUp : (M T)^2 ≤ (Real.pi*A)^2)).trans_eq
      (abs_of_nonneg hPA)
  have H := (le_abs_self (M T)).trans he
  unfold T at hLower
  linarith

end
end OpenProblems.QEDE013
