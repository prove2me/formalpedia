-- Prove2me | solution 1 for TaoFivePrimes.rh_batch01_height_dirichlet_coefficient_enclosure
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T22:20:02.179822+00:00
-- url     : https://prove2.me/submissions/0c24378b-031c-4c2c-9b7c-1ebf0cb0890d

import Definitions.hex_27.hex_6f.Def_TaoFivePrimes_RHBatch01DirichletArithmetic
import Definitions.hex_56.hex_ba.Def_TaoFivePrimes_RHBatch01GammaArithmetic
import Definitions.hex_97.hex_7d.Def_TaoFivePrimes_RHBatch01NormalizedMomentArithmetic
import Mathlib
import Theorems.hex_55.hex_2f.Thm_TaoFivePrimes_rh_high_height_complex_stirling
import Theorems.hex_f9.hex_d5.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_guards
import Theorems.hex_45.hex_6d.Thm_TaoFivePrimes_rh_high_height_scaled_gamma_bound
import Theorems.hex_a9.hex_d5.Thm_TaoFivePrimes_rh_pi_enclosure_700
namespace RHBatch01DirichletCertifiedCoefficients
namespace RHBatch01DirichletArithmetic
export _root_.RHBatch01DirichletArithmetic (bin coefficient compute delta exponent guard logInput loga power)
end RHBatch01DirichletArithmetic
namespace RHBatch01GammaArithmetic
export _root_.RHBatch01GammaArithmetic (Frac P Record add compute log2pi phaseCS round square sum)
end RHBatch01GammaArithmetic
namespace RHBatch01GammaGuards
export _root_.RHBatch01GammaGuards (guard)
end RHBatch01GammaGuards
namespace RHBatch01GenericExpHorner
export _root_.RHBatch01GenericExpHorner (cn cp horner sn sp)
end RHBatch01GenericExpHorner
namespace RHBatch01HomogeneousHorner
export _root_.RHBatch01HomogeneousHorner (hom)
end RHBatch01HomogeneousHorner
namespace RHBatch01LogData
export _root_.RHBatch01LogData (D F coefficients denominator log2 log2pi numerator rounded)
end RHBatch01LogData
namespace RHBatch01MomentArithmetic
export _root_.RHBatch01MomentArithmetic (denominator moment rawPair rotate)
end RHBatch01MomentArithmetic
namespace RHBatch01NegativeExp
export _root_.RHBatch01NegativeExp (denominator en ep numerator seed)
end RHBatch01NegativeExp
section
section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace RHBatch01ScaledApproximation
open Complex
noncomputable def approximant (t : ℝ) : ℂ :=
  let z : ℂ := 1/4+((t/2:ℝ):ℂ)*Complex.I
  Complex.exp ((z-1/2)*Complex.log z-z+(Real.log (2*Real.pi):ℂ)/2+1/(12*z))
lemma error_le (t : ℝ) (ht : 2≤t) :
    ‖(Complex.Gamma (1/4+((t/2:ℝ):ℂ)*Complex.I)-approximant t)*
      (Real.exp (Real.pi*t/4):ℂ)‖≤96/t^3 := by
  let z : ℂ := 1/4+((t/2:ℝ):ℂ)*Complex.I
  have hz : 0<z.re := by norm_num [z]
  have hb : 1≤z.im := by simp [z];linarith
  have he := TaoFivePrimes.rh_high_height_complex_stirling.2 z hz hb
  have hg := TaoFivePrimes.rh_high_height_scaled_gamma_bound.1 (t/2)
  have hg' : ‖Complex.Gamma z‖*Real.exp (Real.pi*t/4)≤6 := by
    convert hg using 1 <;> dsimp [z] <;> congr 1 <;> ring
  have him : z.im=t/2 := by simp [z]
  change ‖(Complex.Gamma z-approximant t)*(Real.exp (Real.pi*t/4):ℂ)‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (2*‖Complex.Gamma z‖/z.im^3)*Real.exp (Real.pi*t/4) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = 2*(‖Complex.Gamma z‖*Real.exp (Real.pi*t/4))/(t/2)^3 := by rw [him];ring
    _ ≤ 2*6/(t/2)^3 := by gcongr
    _ = 96/t^3 := by ring
lemma high_error_le (t : ℝ) (ht : 3289999744≤t) :
    ‖(Complex.Gamma (1/4+((t/2:ℝ):ℂ)*Complex.I)-approximant t)*
      (Real.exp (Real.pi*t/4):ℂ)‖≤1/10^25 := by
  apply (error_le t (by linarith)).trans
  have htp : 0<t := by linarith
  have he : (96:ℝ)/(3289999744:ℝ)^3≤1/10^25 := by norm_num
  apply le_trans _ he
  gcongr
end RHBatch01ScaledApproximation
end
section

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace RHBatch01HomogeneousHorner
noncomputable def realHorner (cs : List ℝ) (x : ℝ) : ℝ := cs.foldr (fun c p => c+x*p) 0
lemma normalized (cs : List Nat) (x y : Nat) (hy : 0 < y) :
    ((hom cs x y:Nat):ℝ)/(y:ℝ)^cs.length=
      (y:ℝ)⁻¹*realHorner (cs.map (fun c : Nat => (c:ℝ))) ((x:ℝ)/(y:ℝ)) := by
  have hy' : (y:ℝ)≠0 := by exact_mod_cast hy.ne'
  induction cs with
  | nil => simp [hom,realHorner]
  | cons c cs ih =>
    simp only [hom,List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      List.map_cons,realHorner,List.foldr_cons]
    change ((c:ℝ)*(y:ℝ)^cs.length+(x:ℝ)*(hom cs x y:Nat))/(y:ℝ)^(cs.length+1)=_
    calc
      _ = (c:ℝ)/(y:ℝ)+((x:ℝ)/(y:ℝ))*((hom cs x y:Nat)/(y:ℝ)^cs.length) := by
        rw [pow_succ]
        field_simp [hy']
      _ = _ := by rw [ih];unfold realHorner;ring
lemma realHorner_div (cs : List ℝ) (x a : ℝ) :
    realHorner (cs.map (fun c => c/a)) x=realHorner cs x/a := by
  induction cs with
  | nil => simp [realHorner]
  | cons c cs ih =>
    simp only [List.map_cons,realHorner,List.foldr_cons]
    change c/a+x*realHorner (cs.map (fun c => c/a)) x=(c+x*realHorner cs x)/a
    rw [ih]
    ring
end RHBatch01HomogeneousHorner

set_option autoImplicit false
set_option maxHeartbeats 0
namespace RHBatch01LogApproximation
noncomputable def reduced (u : ℝ) : ℝ := (u-1)/(u+1)
noncomputable def polynomial (x : ℝ) : ℝ :=
  2*∑ i ∈ Finset.range 40, x^(2*i+1)/(2*i+1:ℝ)
lemma reduced_bounds (u : ℝ) (hu : 1≤u ∧ u≤2) :
    0≤reduced u ∧ reduced u≤1/3 := by
  have hp : 0<u+1 := by linarith
  unfold reduced
  constructor
  · exact div_nonneg (by linarith) hp.le
  · apply (div_le_iff₀ hp).mpr
    linarith
lemma reduced_inverse (u : ℝ) (hu : 1≤u) :
    (1+reduced u)/(1-reduced u)=u := by
  have hp : u+1≠0 := by linarith
  unfold reduced
  field_simp
  ring
lemma log40_error (u : ℝ) (hu : 1≤u ∧ u≤2) :
    |Real.log u-polynomial (reduced u)|≤1/10^38 := by
  let x := reduced u
  have hx : 0≤x ∧ x≤1/3 := reduced_bounds u hu
  have hl := Real.sum_range_sub_log_div_le (x:=x)
    (show |x|<1 by rw [abs_of_nonneg hx.1];linarith) 40
  rw [reduced_inverse u hu.1,abs_of_nonneg hx.1] at hl
  have hs : x^2≤1/9 := by nlinarith
  have hxp : x^81≤(1/3:ℝ)^81 := pow_le_pow_left₀ hx.1 hx.2 _
  have hd : 0<1-x^2 := by linarith
  have he : |Real.log u-polynomial x|=
      2*|1/2*Real.log u-∑ i ∈ Finset.range 40, x^(2*i+1)/(2*i+1:ℝ)| := by
    unfold polynomial
    rw [show Real.log u-2*∑ i ∈ Finset.range 40, x^(2*i+1)/(2*i+1:ℝ)=
      2*(1/2*Real.log u-∑ i ∈ Finset.range 40, x^(2*i+1)/(2*i+1:ℝ)) by ring,abs_mul]
    norm_num
  rw [he]
  calc
    _ ≤ 2*(x^81/(1-x^2)) := by norm_num at hl;gcongr
    _ ≤ 2*((1/3:ℝ)^81/(8/9)) := by gcongr <;> linarith
    _ ≤ _ := by norm_num
end RHBatch01LogApproximation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RHBatch01LogCertificate
open RHBatch01HomogeneousHorner RHBatch01LogApproximation
lemma horner_sum (cs : List Nat) (x : ℝ) :
    realHorner (cs.map (fun c : Nat => (c:ℝ))) x=
      ∑ i ∈ Finset.range cs.length, (cs.getD i 0:ℝ)*x^i := by
  induction cs with
  | nil => simp [realHorner]
  | cons c cs ih =>
    simp only [List.map_cons,realHorner,List.foldr_cons,List.length_cons]
    change (c:ℝ)+x*realHorner (cs.map (fun c : Nat => (c:ℝ))) x=_
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_zero,List.getD_cons_succ,pow_zero,mul_one]
    have hs : (∑ i ∈ Finset.range cs.length, (cs.getD i 0:ℝ)*x^(i+1))=
        x*∑ i ∈ Finset.range cs.length, (cs.getD i 0:ℝ)*x^i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ]
      ring
    rw [hs,ih]
    ring
lemma real_polynomial (cs : List Nat) (F : Nat) (hF : 0 < F) (hlen : cs.length=40)
    (hc : ∀ i<40, (2*i+1)*cs.getD i 0=F) (x : ℝ) :
    2*x*(realHorner (cs.map (fun c : Nat => (c:ℝ))) (x^2)/(F:ℝ))=polynomial x := by
  have hF' : (F:ℝ)≠0 := by exact_mod_cast hF.ne'
  rw [horner_sum,hlen,Finset.sum_div,Finset.mul_sum]
  unfold polynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hic : i<40 := Finset.mem_range.mp hi
  have he : (2*(i:ℝ)+1)*(cs.getD i 0:ℝ)=(F:ℝ) := by exact_mod_cast hc i hic
  have hk : (2*(i:ℝ)+1)≠0 := by positivity
  have hdiv : (cs.getD i 0:ℝ)/(F:ℝ)=1/(2*(i:ℝ)+1) := by
    apply (div_eq_div_iff hF' hk).mpr
    simpa only [one_mul,mul_one,mul_comm] using he
  calc
    _ = 2*x*((cs.getD i 0:ℝ)/(F:ℝ))*(x^2)^i := by ring
    _ = 2*x*(1/(2*(i:ℝ)+1))*(x^2)^i := by rw [hdiv]
    _ = _ := by rw [←pow_mul,pow_succ];ring
lemma fraction_identity (cs : List Nat) (F p q : Nat) (hF : 0 < F) (hq : 0 < q)
    (hlen : cs.length=40) (hc : ∀ i<40, (2*i+1)*cs.getD i 0=F) :
    ((2*p*q*hom cs (p^2) (q^2):Nat):ℝ)/((q:ℝ)^(2*cs.length)*(F:ℝ))=
      polynomial ((p:ℝ)/(q:ℝ)) := by
  have hq' : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have hF' : (F:ℝ)≠0 := by exact_mod_cast hF.ne'
  have hn := normalized cs (p^2) (q^2) (by positivity : 0 < q^2)
  simp only [Nat.cast_pow,←pow_mul] at hn
  rw [←div_pow] at hn
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = (2*(p:ℝ)*(q:ℝ)/(F:ℝ))*((hom cs (p^2) (q^2):Nat)/(q:ℝ)^(2*cs.length)) := by ring
    _ = (2*(p:ℝ)*(q:ℝ)/(F:ℝ))*(((q:ℝ)^2)⁻¹*
      realHorner (cs.map (fun c : Nat => (c:ℝ))) (((p:ℝ)/(q:ℝ))^2)) := by rw [hn]
    _ = 2*((p:ℝ)/(q:ℝ))*(realHorner (cs.map (fun c : Nat => (c:ℝ)))
      (((p:ℝ)/(q:ℝ))^2)/(F:ℝ)) := by field_simp [hq',hF']
    _ = _ := real_polynomial cs F hF hlen hc _
end RHBatch01LogCertificate

set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01DyadicRounding
lemma nat_division_error (a b : Nat) (hb : 0 < b) :
    |(a:ℝ)/b-((a/b:Nat):ℝ)|≤1 := by
  have hbr : (0:ℝ)<b := by exact_mod_cast hb
  have hr : (0:ℝ)≤(a%b:Nat) := Nat.cast_nonneg _
  have hl : ((a%b:Nat):ℝ)<b := by exact_mod_cast Nat.mod_lt a hb
  have he : ((a/b:Nat):ℝ)*(b:ℝ)+((a%b:Nat):ℝ)=(a:ℝ) := by
    exact_mod_cast Nat.div_add_mod' a b
  have hq : (a:ℝ)/b-((a/b:Nat):ℝ)=((a%b:Nat):ℝ)/b := by
    apply (eq_div_iff hbr.ne').mpr
    field_simp
    linarith
  rw [hq,abs_of_nonneg (div_nonneg hr hbr.le)]
  exact (div_le_one hbr).mpr hl.le
lemma scaled_rounding_error (a b D : Nat) (hb : 0 < b) (hD : 0 < D) :
    |(a:ℝ)/b-((a*D/b:Nat):ℝ)/D|≤1/(D:ℝ) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have he := nat_division_error (a*D) b hb
  have hq : (a:ℝ)/b-((a*D/b:Nat):ℝ)/D=
      (((a*D:Nat):ℝ)/b-((a*D/b:Nat):ℝ))/D := by
    push_cast
    field_simp
  rw [hq,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right he hd.le
lemma complex_rounding_error (a c b D : Nat) (hb : 0 < b) (hD : 0 < D) :
    ‖((a:ℂ)+(c:ℂ)*I)/(b:ℂ)-
      (((a*D/b:Nat):ℂ)+((c*D/b:Nat):ℂ)*I)/(D:ℂ)‖≤2/(D:ℝ) := by
  have hr := scaled_rounding_error a b D hb hD
  have hi := scaled_rounding_error c b D hb hD
  have he : ((a:ℂ)+(c:ℂ)*I)/(b:ℂ)-
      (((a*D/b:Nat):ℂ)+((c*D/b:Nat):ℂ)*I)/(D:ℂ)=
      (((a:ℝ)/b-((a*D/b:Nat):ℝ)/D:ℝ):ℂ)+
        (((c:ℝ)/b-((c*D/b:Nat):ℝ)/D:ℝ):ℂ)*I := by push_cast;ring
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  exact (add_le_add hr hi).trans_eq (by ring)
end RHBatch01DyadicRounding

set_option autoImplicit false
set_option maxHeartbeats 0
namespace RHBatch01LogData
open RHBatch01HomogeneousHorner RHBatch01LogApproximation RHBatch01LogCertificate RHBatch01DyadicRounding
theorem coefficient_check : (List.range 40).all
    (fun i => decide ((2*i+1)*coefficients.getD i 0=F))=true := by decide +kernel
lemma coefficient_identity (i : Nat) (hi : i<40) :
    (2*i+1)*coefficients.getD i 0=F := by
  have h := List.all_eq_true.mp coefficient_check i (List.mem_range.mpr hi)
  exact of_decide_eq_true h
noncomputable def approximation (p q : Nat) : ℝ :=
  ((2*p*q*hom coefficients (p^2) (q^2):Nat):ℝ)/((q:ℝ)^80*(F:ℝ))
lemma approximation_eq (p q : Nat) (hq : 0 < q) :
    approximation p q=polynomial ((p:ℝ)/(q:ℝ)) := by
  simpa only [approximation,show coefficients.length=40 from rfl] using
    fraction_identity coefficients F p q (by decide) hq rfl coefficient_identity
lemma rounded_error (p q D : Nat) (hq : 0 < q) (hD : 0 < D) :
    |approximation p q-(rounded p q D:ℝ)/D|≤1/(D:ℝ) := by
  have hd : 0 < denominator q := by unfold denominator F;positivity
  simpa only [approximation,numerator,denominator,rounded,Nat.cast_mul,Nat.cast_pow] using
    scaled_rounding_error (numerator p q) (denominator q) D hd hD
end RHBatch01LogData

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace RHBatch01LogData
open RHBatch01LogApproximation
lemma ratio_bounds (p q : Nat) (hq : 0 < q) (hp : 3*p≤q) :
    1≤((q:ℝ)+p)/((q:ℝ)-p) ∧ ((q:ℝ)+p)/((q:ℝ)-p)≤2 := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hp' : 3*(p:ℝ)≤q := by exact_mod_cast hp
  have hpos : 0<(q:ℝ)-p := by nlinarith [Nat.cast_nonneg (α:=ℝ) p]
  constructor
  · apply (le_div_iff₀ hpos).mpr
    nlinarith [Nat.cast_nonneg (α:=ℝ) p]
  · apply (div_le_iff₀ hpos).mpr
    nlinarith
lemma ratio_reduced (p q : Nat) (hq : 0 < q) (hp : 3*p≤q) :
    reduced (((q:ℝ)+p)/((q:ℝ)-p))=(p:ℝ)/(q:ℝ) := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hp' : 3*(p:ℝ)≤q := by exact_mod_cast hp
  have hd : (q:ℝ)-p≠0 := by nlinarith [Nat.cast_nonneg (α:=ℝ) p]
  have hn : (q:ℝ)+p+(q-p)≠0 := by linarith
  unfold reduced
  field_simp [hq'.ne',hd]
  <;> ring
lemma log_rounded_error (p q D : Nat) (hq : 0 < q) (hD : 0 < D) (hp : 3*p≤q) :
    |Real.log (((q:ℝ)+p)/((q:ℝ)-p))-(rounded p q D:ℝ)/D|≤
      1/(D:ℝ)+1/10^38 := by
  have ha := log40_error (((q:ℝ)+p)/((q:ℝ)-p)) (ratio_bounds p q hq hp)
  rw [ratio_reduced p q hq hp,←approximation_eq p q hq] at ha
  have hr := rounded_error p q D hq hD
  calc
    _ ≤ |Real.log (((q:ℝ)+p)/((q:ℝ)-p))-approximation p q|+
      |approximation p q-(rounded p q D:ℝ)/D| := abs_sub_le _ _ _
    _ ≤ 1/10^38+1/(D:ℝ) := add_le_add ha hr
    _ = _ := by ring
end RHBatch01LogData

set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace RHBatch01PiSeed
noncomputable def numerator50 : Nat := 314159265358979323846264338327950288419716939937510
lemma seed50 : (numerator50:ℝ)/10^50≤Real.pi ∧
    Real.pi≤(numerator50+1:ℝ)/10^50 := by
  have hp := TaoFivePrimes.rh_pi_enclosure_700
  have hl : (numerator50:ℝ)/10^50≤(TaoFivePrimes_RHPi700Numerator:ℝ)/10^700 := by
    norm_num [numerator50,TaoFivePrimes_RHPi700Numerator]
  have hu : (TaoFivePrimes_RHPi700Numerator+1:ℝ)/10^700≤(numerator50+1:ℝ)/10^50 := by
    norm_num [numerator50,TaoFivePrimes_RHPi700Numerator]
  exact ⟨hl.trans hp.1,hp.2.trans hu⟩
end RHBatch01PiSeed

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RHBatch01LogData
lemma log2_checked : rounded 1 3 D=log2 := by decide +kernel
lemma log2_error : |Real.log 2-(log2:ℝ)/D|≤1/(D:ℝ)+1/10^38 := by
  have h := log_rounded_error 1 3 D (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  rw [log2_checked] at h
  convert h using 1 <;> norm_num
lemma logb_error (bn : Nat) (hbn : 2^36≤bn ∧ bn≤2^37) :
    |Real.log ((bn:ℝ)/64)-
      ((30*log2+rounded (bn-2^36) (bn+2^36) D:Nat):ℝ)/D|≤
        31*(1/(D:ℝ)+1/10^38) := by
  have hD : 0 < D := by decide
  have hq : 0 < bn+2^36 := by omega
  have hp : 3*(bn-2^36)≤bn+2^36 := by omega
  have h := log_rounded_error (bn-2^36) (bn+2^36) D hq hD hp
  have hn : (bn:ℝ)>0 := by exact_mod_cast (show 0 < bn by omega)
  have he : (((bn+2^36:Nat):ℝ)+(bn-2^36:Nat))/
      (((bn+2^36:Nat):ℝ)-(bn-2^36:Nat))=(bn:ℝ)/(2:ℝ)^36 := by
    rw [Nat.cast_sub hbn.1]
    push_cast
    norm_num
    ring
  rw [he] at h
  have hl : Real.log ((bn:ℝ)/64)=30*Real.log 2+Real.log ((bn:ℝ)/(2:ℝ)^36) := by
    rw [Real.log_div hn.ne' (by norm_num : (64:ℝ)≠0),
      Real.log_div hn.ne' (by norm_num : (2:ℝ)^36≠0),Real.log_pow]
    have hs : Real.log (64:ℝ)=6*Real.log 2 := by
      rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow];norm_num
    rw [hs]
    ring
  have herr : Real.log ((bn:ℝ)/64)-
      ((30*log2+rounded (bn-2^36) (bn+2^36) D:Nat):ℝ)/D=
      30*(Real.log 2-(log2:ℝ)/D)+
      (Real.log ((bn:ℝ)/(2:ℝ)^36)-(rounded (bn-2^36) (bn+2^36) D:ℝ)/D) := by
    rw [hl]
    push_cast
    ring
  rw [herr]
  calc
    _ ≤ |30*(Real.log 2-(log2:ℝ)/D)|+
      |Real.log ((bn:ℝ)/(2:ℝ)^36)-(rounded (bn-2^36) (bn+2^36) D:ℝ)/D| := abs_add_le _ _
    _ = 30*|Real.log 2-(log2:ℝ)/D|+
      |Real.log ((bn:ℝ)/(2:ℝ)^36)-(rounded (bn-2^36) (bn+2^36) D:ℝ)/D| := by
        rw [abs_mul];norm_num
    _ ≤ 30*(1/(D:ℝ)+1/10^38)+(1/(D:ℝ)+1/10^38) := by
      exact add_le_add (mul_le_mul_of_nonneg_left log2_error (by norm_num)) h
    _ = _ := by ring
end RHBatch01LogData

set_option autoImplicit false
set_option maxHeartbeats 0
open Complex CauSeq Finset
namespace RHBatch01Taylor
lemma exp_factorial_remainder (z : ℂ) (n : Nat) :
    ‖Complex.exp z-∑ k ∈ Finset.range n, z^k/(k.factorial:ℂ)‖≤
      (‖z‖^n/(n.factorial:ℝ))*Real.exp ‖z‖ := by
  rw [←CauSeq.lim_const (abv:=norm) (∑ k ∈ Finset.range n, z^k/(k.factorial:ℂ)),
    Complex.exp,sub_eq_add_neg,←CauSeq.lim_neg]
  rw [CauSeq.lim_add (Complex.exp' z) (-CauSeq.const norm (∑ k ∈ Finset.range n, z^k/(k.factorial:ℂ))),
    ←Complex.lim_norm]
  refine CauSeq.lim_le (CauSeq.le_of_exists ⟨n,fun j hj => ?_⟩)
  simp_rw [←sub_eq_add_neg]
  change ‖(∑ k ∈ Finset.range j, z^k/(k.factorial:ℂ))-
    ∑ k ∈ Finset.range n, z^k/(k.factorial:ℂ)‖≤_
  let m := j-n
  have he : j=n+m := (Nat.add_sub_of_le hj).symm
  rw [he,Finset.sum_range_add_sub_sum_range]
  calc
    _ ≤ ∑ k ∈ Finset.range m, ‖z^(n+k)/((n+k).factorial:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range m, (‖z‖^n/(n.factorial:ℝ))*(‖z‖^k/(k.factorial:ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      simp only [norm_div,Complex.norm_pow,norm_natCast,pow_add,norm_mul]
      rw [div_mul_div_comm]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n k)
    _ = (‖z‖^n/(n.factorial:ℝ))*(∑ k ∈ Finset.range m, ‖z‖^k/(k.factorial:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (norm_nonneg z) m) (by positivity)
end RHBatch01Taylor

set_option autoImplicit false
set_option maxHeartbeats 0
namespace RHBatch01GenericExpHorner
open Complex
lemma exp32_error (z : ℂ) (hz : ‖z‖≤1/2) :
    ‖Complex.exp z-∑ k ∈ Finset.range 32, z^k/(k.factorial:ℂ)‖≤1/10^40 := by
  have hp : ‖z‖^32≤(1/2:ℝ)^32 := pow_le_pow_left₀ (norm_nonneg _) hz _
  have he : Real.exp ‖z‖≤3 := le_trans (Real.exp_le_exp.mpr (by linarith)) Real.exp_one_lt_three.le
  calc
    _ ≤ (‖z‖^32/((32).factorial:ℝ))*Real.exp ‖z‖ := RHBatch01Taylor.exp_factorial_remainder z 32
    _ ≤ ((1/2:ℝ)^32/((32).factorial:ℝ))*3 := mul_le_mul
      (div_le_div_of_nonneg_right hp (by positivity)) he (by positivity) (by positivity)
    _ ≤ _ := by norm_num

lemma cast_horner (cs : List Nat) (x : Nat) :
    ((horner cs x:Nat):ℝ)=(cs.map (fun c : Nat => (c:ℝ))).foldr (fun c p => c+(x:ℝ)*p) 0 := by
  induction cs with
  | nil => simp [horner]
  | cons c cs ih =>
    change ((c+x*horner cs x:Nat):ℝ)=_
    simp only [Nat.cast_add,Nat.cast_mul,List.map_cons,List.foldr_cons,ih]
lemma polynomial_identity (D d : Nat) (hD : 0<D)
    (hc : d^2*horner (cn D) (d^4)≤horner (cp D) (d^4))
    (hs : d^2*horner (sn D) (d^4)≤horner (sp D) (d^4)) :
    (((horner (cp D) (d^4)-d^2*horner (cn D) (d^4):Nat):ℂ)+
      ((d*(horner (sp D) (d^4)-d^2*horner (sn D) (d^4)):Nat):ℂ)*I)/
        ((D:ℂ)^31*((31).factorial:ℂ))=
    ∑ k ∈ Finset.range 32, (((d:ℂ)/(D:ℂ))*I)^k/(k.factorial:ℂ) := by
  have hd : (D:ℂ)≠0 := by exact_mod_cast hD.ne'
  simp only [Nat.cast_sub hc,Nat.cast_sub hs,Nat.cast_mul,Nat.cast_pow]
  simp only [horner,cp,cn,sp,sn,List.foldr_cons,List.foldr_nil,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  simp only [mul_pow,div_pow]
  norm_num [Finset.sum_range_succ,Complex.I_pow_eq_pow_mod,Complex.I_sq]
  field_simp [hd]
  ring_nf
  simp only [Complex.I_sq,Complex.I_pow_three]
  ring
end RHBatch01GenericExpHorner

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RHBatch01NegativeExp
open Complex RHBatch01GenericExpHorner RHBatch01DyadicRounding
lemma polynomial_identity (D d : Nat) (hD : 0 < D)
    (hp : d*horner (en D) (d^2)≤horner (ep D) (d^2)) :
    (((horner (ep D) (d^2)-d*horner (en D) (d^2):Nat):ℂ)/
      ((D:ℂ)^31*((31).factorial:ℂ)))=
      ∑ k ∈ Finset.range 32, (-(d:ℂ)/(D:ℂ))^k/(k.factorial:ℂ) := by
  have hd : (D:ℂ)≠0 := by exact_mod_cast hD.ne'
  simp only [Nat.cast_sub hp,Nat.cast_mul,Nat.cast_pow]
  simp only [horner,ep,en,List.foldr_cons,List.foldr_nil,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  norm_num [Finset.sum_range_succ]
  field_simp [hd]
  ring
lemma enclosure (D d : Nat) (hD : 0 < D) (hd : 2*d≤D)
    (hp : d*horner (en D) (d^2)≤horner (ep D) (d^2)) :
    ‖((seed D d:ℂ)/(D:ℂ))-Complex.exp (-(d:ℂ)/(D:ℂ))‖≤
      1/(D:ℝ)+1/10^40 := by
  let p : ℂ := (numerator D d:ℂ)/(denominator D:ℂ)
  have hden : 0 < denominator D := by unfold denominator;positivity
  have hr := scaled_rounding_error (numerator D d) (denominator D) D hden hD
  have hrr : ‖p-(seed D d:ℂ)/(D:ℂ)‖≤1/(D:ℝ) := by
    simpa only [p,seed,←Complex.ofReal_natCast,←Complex.ofReal_div,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hr
  have hi : p=∑ k ∈ Finset.range 32, (-(d:ℂ)/(D:ℂ))^k/(k.factorial:ℂ) := by
    simpa only [p,numerator,denominator,Nat.cast_mul,Nat.cast_pow] using polynomial_identity D d hD hp
  have hz : ‖-(d:ℂ)/(D:ℂ)‖≤1/2 := by
    rw [norm_div,norm_neg,Complex.norm_natCast,Complex.norm_natCast]
    apply (div_le_iff₀ (show (0:ℝ)<D by exact_mod_cast hD)).mpr
    have h : (2:ℝ)*d≤D := by exact_mod_cast hd
    linarith
  have he := exp32_error (-(d:ℂ)/(D:ℂ)) hz
  rw [←hi] at he
  calc
    _ ≤ ‖(seed D d:ℂ)/(D:ℂ)-p‖+‖p-Complex.exp (-(d:ℂ)/(D:ℂ))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add ((norm_sub_rev _ _).trans_le hrr) ((norm_sub_rev _ _).trans_le he)
end RHBatch01NegativeExp

set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01ExpEnclosure
open RHBatch01GenericExpHorner RHBatch01DyadicRounding
noncomputable def cosNumerator (D d : Nat) : Nat := horner (cp D) (d^4)-d^2*horner (cn D) (d^4)
noncomputable def sinNumerator (D d : Nat) : Nat := d*(horner (sp D) (d^4)-d^2*horner (sn D) (d^4))
noncomputable def denominator (D : Nat) : Nat := D^31*(31).factorial
noncomputable def approximation (D d : Nat) : ℂ :=
  (((cosNumerator D d*D/denominator D:Nat):ℂ)+
    ((sinNumerator D d*D/denominator D:Nat):ℂ)*I)/(D:ℂ)
lemma enclosure (D d : Nat) (hD : 0 < D) (hd : 2*d≤D)
    (hc : d^2*horner (cn D) (d^4)≤horner (cp D) (d^4))
    (hs : d^2*horner (sn D) (d^4)≤horner (sp D) (d^4)) :
    ‖approximation D d-Complex.exp (((d:ℂ)/(D:ℂ))*I)‖≤2/(D:ℝ)+1/10^40 := by
  have hq : 0 < denominator D := by unfold denominator;positivity
  let p : ℂ := ((cosNumerator D d:ℂ)+(sinNumerator D d:ℂ)*I)/(denominator D:ℂ)
  have hp : p=∑ k ∈ Finset.range 32, (((d:ℂ)/(D:ℂ))*I)^k/(k.factorial:ℂ) := by
    simpa only [p,cosNumerator,sinNumerator,denominator,Nat.cast_mul,Nat.cast_pow]
      using polynomial_identity D d hD hc hs
  have hr : ‖p-approximation D d‖≤2/(D:ℝ) :=
    complex_rounding_error (cosNumerator D d) (sinNumerator D d) (denominator D) D hq hD
  have hz : ‖((d:ℂ)/(D:ℂ))*I‖≤1/2 := by
    rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_I,mul_one]
    apply (div_le_iff₀ (show (0:ℝ)<D by exact_mod_cast hD)).mpr
    have hd' : (2:ℝ)*d≤D := by exact_mod_cast hd
    linarith
  have he := exp32_error (((d:ℂ)/(D:ℂ))*I) hz
  rw [←hp] at he
  calc
    _ ≤ ‖approximation D d-p‖+‖p-Complex.exp (((d:ℂ)/(D:ℂ))*I)‖ := by
      calc
        _ = ‖(approximation D d-p)+(p-Complex.exp (((d:ℂ)/(D:ℂ))*I))‖ := by congr 1;ring
        _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add ((norm_sub_rev (approximation D d) p).trans_le hr)
      ((norm_sub_rev p (Complex.exp (((d:ℂ)/(D:ℂ))*I))).trans_le he)
lemma phase_lipschitz (x y : ℝ) :
    ‖Complex.exp (I*(x:ℂ))-Complex.exp (I*(y:ℂ))‖≤|x-y| := by
  have he : Complex.exp (I*(x:ℂ))-Complex.exp (I*(y:ℂ))=
      Complex.exp (I*(y:ℂ))*(Complex.exp (I*((x-y:ℝ):ℂ))-1) := by
    rw [mul_sub,mul_one,←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp]
  simp only [mul_re,I_re,I_im,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_self,Real.exp_zero,one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y)
lemma power_error (z w : ℂ) (ε : ℝ) (hε : 0≤ε) (hz : ‖z‖≤2)
    (hw : ‖w‖≤1) (he : ‖z-w‖≤ε) (n : Nat) :
    ‖z^n-w^n‖≤((2:ℝ)^n-1)*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hwp : ‖w^n‖≤1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hw
    calc
      _ = ‖z*(z^n-w^n)+(z-w)*w^n‖ := by congr 1;ring
      _ ≤ ‖z*(z^n-w^n)‖+‖(z-w)*w^n‖ := norm_add_le _ _
      _ ≤ 2*(((2:ℝ)^n-1)*ε)+ε*1 := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul hz ih (norm_nonneg _) (by norm_num))
          (mul_le_mul he hwp (norm_nonneg _) hε)
      _ = _ := by rw [pow_succ];ring
end RHBatch01ExpEnclosure

set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01DyadicRounding
lemma int_division_error (a : Int) (b : Nat) (hb : 0 < b) :
    |(a:ℝ)/b-((a/(b:Int):Int):ℝ)|≤1 := by
  have hbi : (0:Int)<b := by exact_mod_cast hb
  have hbr : (0:ℝ)<b := by exact_mod_cast hb
  have hr : (0:ℝ)≤((a%(b:Int):Int):ℝ) := by exact_mod_cast Int.emod_nonneg a hbi.ne'
  have hl : ((a%(b:Int):Int):ℝ)<b := by exact_mod_cast Int.emod_lt_of_pos a hbi
  have he : ((a/(b:Int):Int):ℝ)*(b:ℝ)+((a%(b:Int):Int):ℝ)=(a:ℝ) := by
    exact_mod_cast Int.ediv_mul_add_emod a (b:Int)
  have hq : (a:ℝ)/b-((a/(b:Int):Int):ℝ)=((a%(b:Int):Int):ℝ)/b := by
    apply (eq_div_iff hbr.ne').mpr
    field_simp
    linarith
  rw [hq,abs_of_nonneg (div_nonneg hr hbr.le)]
  exact (div_le_one hbr).mpr hl.le
lemma int_scaled_rounding_error (a : Int) (b D : Nat) (hb : 0 < b) (hD : 0 < D) :
    |(a:ℝ)/b-((a*(D:Int)/(b:Int):Int):ℝ)/D|≤1/(D:ℝ) := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have he := int_division_error (a*(D:Int)) b hb
  have hq : (a:ℝ)/b-((a*(D:Int)/(b:Int):Int):ℝ)/D=
      (((a*(D:Int):Int):ℝ)/b-((a*(D:Int)/(b:Int):Int):ℝ))/D := by push_cast;field_simp
  rw [hq,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right he hd.le
lemma int_complex_rounding_error (a c : Int) (b D : Nat) (hb : 0 < b) (hD : 0 < D) :
    ‖((a:ℂ)+(c:ℂ)*I)/(b:ℂ)-
      (((a*(D:Int)/(b:Int):Int):ℂ)+((c*(D:Int)/(b:Int):Int):ℂ)*I)/(D:ℂ)‖≤2/(D:ℝ) := by
  have hr := int_scaled_rounding_error a b D hb hD
  have hi := int_scaled_rounding_error c b D hb hD
  have he : ((a:ℂ)+(c:ℂ)*I)/(b:ℂ)-
      (((a*(D:Int)/(b:Int):Int):ℂ)+((c*(D:Int)/(b:Int):Int):ℂ)*I)/(D:ℂ)=
      (((a:ℝ)/b-((a*(D:Int)/(b:Int):Int):ℝ)/D:ℝ):ℂ)+
        (((c:ℝ)/b-((c*(D:Int)/(b:Int):Int):ℝ)/D:ℝ):ℂ)*I := by push_cast;ring
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  exact (add_le_add hr hi).trans_eq (by ring)
end RHBatch01DyadicRounding

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace RHBatch01GammaArithmetic
noncomputable def value (a : Frac) : ℝ := (a.1:ℝ)/(a.2:ℝ)
lemma value_add (a b : Frac) (ha : 0 < a.2) (hb : 0 < b.2) :
    value (add a b)=value a+value b := by
  have ha' : (a.2:ℝ)≠0 := by exact_mod_cast ha.ne'
  have hb' : (b.2:ℝ)≠0 := by exact_mod_cast hb.ne'
  simp only [value,add,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp
lemma denominator_positive (xs : List Frac) (hx : ∀ a∈xs,0 < a.2) :
    0 < (sum xs).2 := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih =>
    have ha := hx a (List.mem_cons_self ..)
    have hb := ih (fun b hb => hx b (List.mem_cons_of_mem _ hb))
    exact Nat.mul_pos ha hb
lemma value_sum (xs : List Frac) (hx : ∀ a∈xs,0 < a.2) :
    value (sum xs)=(xs.map value).sum := by
  induction xs with
  | nil => simp [sum,value]
  | cons a xs ih =>
    have ha := hx a (List.mem_cons_self ..)
    have hxs : ∀ b∈xs,0 < b.2 := fun b hb => hx b (List.mem_cons_of_mem _ hb)
    change value (add a (sum xs))=value a+(xs.map value).sum
    rw [value_add a (sum xs) ha (denominator_positive xs hxs),ih hxs]
lemma rounding_error (a : Frac) (ha : 0 < a.2) :
    |value a-(round a:ℝ)/RHBatch01LogData.D|≤1/(RHBatch01LogData.D:ℝ) := by
  exact RHBatch01DyadicRounding.int_scaled_rounding_error a.1 a.2 RHBatch01LogData.D ha (by decide)
end RHBatch01GammaArithmetic

set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex Set
namespace RHBatch01StirlingLog
noncomputable def small (b : ℝ) : ℂ := ((-1/(4*b):ℝ):ℂ)*I
lemma small_norm (b : ℝ) (hb : 0 < b) : ‖small b‖=1/(4*b) := by
  rw [small,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  rw [show (-1/(4*b):ℝ)= -(1/(4*b)) by ring,abs_neg,abs_of_pos (by positivity)]
lemma log_reduction (b : ℝ) (hb : 0 < b) :
    Complex.log (1/4+(b:ℂ)*I)=((Real.log b:ℝ):ℂ)+
      ((Real.pi/2:ℝ):ℂ)*I+Complex.log (1+small b) := by
  have hn : (1+small b).re=1 := by
    unfold small
    simp only [add_re,one_re,mul_re,ofReal_re,ofReal_im,I_re,I_im]
    ring
  have hi : (1+small b).im<0 := by
    unfold small
    simp only [add_im,one_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,
      mul_one,zero_mul,add_zero,zero_add]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hne : 1+small b≠0 := by intro h;rw [h] at hn;norm_num at hn
  have ha := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [hn];norm_num))
  have han := Complex.arg_neg_iff.mpr hi
  have haI : Complex.arg I+Complex.arg (1+small b)∈Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]
    constructor <;> linarith [Real.pi_pos]
  have hf : 1/4+(b:ℂ)*I=(b:ℂ)*(I*(1+small b)) := by
    unfold small
    push_cast
    have hb' : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
    field_simp [hb']
    ring_nf
    simp only [I_sq]
    ring
  rw [hf,Complex.log_ofReal_mul hb (mul_ne_zero I_ne_zero hne),
    Complex.log_mul I_ne_zero hne haI,Complex.log_I]
  push_cast
  ring
noncomputable def approximation (b : ℝ) : ℂ :=
  ((Real.log b:ℝ):ℂ)+((Real.pi/2:ℝ):ℂ)*I+Complex.logTaylor 4 (small b)
lemma log_reduction_error (b : ℝ) (hb : 1500000000≤b) :
    ‖Complex.log (1/4+(b:ℂ)*I)-approximation b‖≤1/10^39 := by
  have hb0 : 0 < b := by linarith
  have hs : ‖small b‖≤1/6000000000 := by
    rw [small_norm b hb0]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hs1 : ‖small b‖<1 := by linarith
  have hg := Complex.norm_log_sub_logTaylor_le 3 hs1
  have hp : ‖small b‖^4≤(1/6000000000:ℝ)^4 := pow_le_pow_left₀ (norm_nonneg _) hs _
  have hi : (1-‖small b‖)⁻¹≤2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1-‖small b‖)).mpr
    linarith
  have he : Complex.log (1/4+(b:ℂ)*I)-approximation b=
      Complex.log (1+small b)-Complex.logTaylor 4 (small b) := by
    rw [log_reduction b hb0]
    unfold approximation
    ring
  rw [he]
  calc
    _ ≤ ‖small b‖^4*(1-‖small b‖)⁻¹/4 := by norm_num at hg;exact hg
    _ ≤ ((1/6000000000:ℝ)^4*2)/4 := by gcongr
    _ ≤ _ := by norm_num
end RHBatch01StirlingLog

set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01StirlingLog
noncomputable def realPart (b t : ℝ) : ℝ :=
  -Real.log b/4+Real.log (2*Real.pi)/2-5/(384*b^2)+
    1/(48*(b^2+1/16))-t^2/800
noncomputable def phasePart (b : ℝ) : ℝ :=
  b*(Real.log b-1)-Real.pi/8+3/(32*b)-1/(768*b^3)-b/(12*(b^2+1/16))
noncomputable def exponent (b t : ℝ) : ℂ :=
  let z : ℂ := 1/4+(b:ℂ)*I
  (z-1/2)*approximation b-z+(Real.log (2*Real.pi):ℂ)/2+1/(12*z)+
    ((Real.pi*b/2-t^2/800:ℝ):ℂ)
lemma elementary_formula (b t : ℝ) (hb : 0 < b) :
    exponent b t=(realPart b t:ℂ)+(phasePart b:ℂ)*I := by
  have hb' : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
  have hz : (1/4+(b:ℂ)*I:ℂ)≠0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
  have hd : (b:ℂ)^2+1/16≠0 := by
    have hr : (b^2+1/16:ℝ)≠0 := by positivity
    have hc := Complex.ofReal_ne_zero.mpr hr
    push_cast at hc
    exact hc
  have hA : (1+(b:ℂ)*I*4:ℂ)≠0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
  have hB : (1+(b:ℂ)^2*16:ℂ)≠0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [pow_two,Complex.mul_re,Complex.mul_im] at he
    nlinarith [sq_nonneg b]
  unfold exponent realPart phasePart approximation small Complex.logTaylor
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,zero_pow,one_pow,pow_zero,
    Nat.cast_ofNat,div_zero,mul_zero,zero_mul,add_zero,zero_add,one_mul,mul_one]
  push_cast
  field_simp [hb',hz,hd]
  ring_nf
  simp only [Complex.I_sq,Complex.I_pow_three,Complex.I_pow_four]
  field_simp [hA,hB]
  ring_nf
  simp only [Complex.I_sq,Complex.I_pow_three,Complex.I_pow_four]
  ring
end RHBatch01StirlingLog

set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01ExpPerturbation
lemma exp_error (z w : ℂ) (h : ‖w-z‖≤1) :
    ‖Complex.exp z-Complex.exp w‖≤2*‖Complex.exp z‖*‖w-z‖ := by
  have he : Complex.exp w-Complex.exp z=
      Complex.exp z*(Complex.exp (w-z)-1) := by
    rw [mul_sub,mul_one,←Complex.exp_add]
    congr 1
    ring
  rw [norm_sub_rev (Complex.exp z) (Complex.exp w),he,norm_mul]
  have hp := mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le h) (norm_nonneg (Complex.exp z))
  convert hp using 1 <;> first | rfl | ring
lemma square_error (a b : ℂ) (ε : ℝ) (hε : 0≤ε ∧ ε≤1)
    (hb : ‖b‖≤1) (he : ‖a-b‖≤ε) : ‖a^2-b^2‖≤3*ε := by
  have ha : ‖a‖≤2 := by
    have h := norm_sub_le_norm_sub_add_norm_sub a b 0
    simp only [sub_zero] at h
    linarith
  calc
    _ = ‖(a-b)*(a+b)‖ := by congr 1;ring
    _ = ‖a-b‖*‖a+b‖ := norm_mul _ _
    _ ≤ ε*(2+1) := mul_le_mul he ((norm_add_le _ _).trans (add_le_add ha hb))
      (norm_nonneg _) hε.1
    _ = _ := by ring
lemma repeated_square_error (a b : ℂ) (ε : ℝ) (hε : 0≤ε) (hb : ‖b‖≤1)
    (he : ‖a-b‖≤ε) (n : Nat) (hn : (3:ℝ)^n*ε≤1) :
    ‖a^(2^n)-b^(2^n)‖≤(3:ℝ)^n*ε := by
  induction n with
  | zero => simpa only [pow_zero,pow_one,one_mul] using he
  | succ n ih =>
    have hp : (3:ℝ)^n*ε≤1 := by
      have hmono : (3:ℝ)^n≤3^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact le_trans (mul_le_mul_of_nonneg_right hmono hε) hn
    have hi := ih hp
    have hb' : ‖b^(2^n)‖≤1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hb
    have hs := square_error (a^(2^n)) (b^(2^n)) ((3:ℝ)^n*ε) ⟨by positivity,hp⟩ hb' hi
    rw [show (2:Nat)^(n+1)=2^n*2 by rw [pow_succ],pow_mul,pow_mul]
    rw [show (3:ℝ)^(n+1)*ε=3*((3:ℝ)^n*ε) by rw [pow_succ];ring]
    exact hs
end RHBatch01ExpPerturbation

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Complex
namespace RHBatch01GammaElementary
open RHBatch01StirlingLog RHBatch01ExpPerturbation
noncomputable def trueExponent (b t : ℝ) : ℂ :=
  let z : ℂ := 1/4+(b:ℂ)*I
  (z-1/2)*Complex.log z-z+(Real.log (2*Real.pi):ℂ)/2+1/(12*z)+
    ((Real.pi*b/2-t^2/800:ℝ):ℂ)
lemma exponent_error (b t : ℝ) (hb : 1500000000≤b ∧ b≤2000000000) :
    ‖exponent b t-trueExponent b t‖≤3/10^30 := by
  let z : ℂ := 1/4+(b:ℂ)*I
  have he : exponent b t-trueExponent b t=(z-1/2)*(approximation b-Complex.log z) := by
    unfold exponent trueExponent
    dsimp [z]
    ring
  have hn : ‖z-1/2‖≤3000000000 := by
    have hz : z-1/2=((-1/4:ℝ):ℂ)+(b:ℂ)*I := by dsimp [z];push_cast;ring
    rw [hz]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
      norm_I,mul_one,abs_of_nonneg (by linarith : 0≤b)]
    norm_num
    linarith
  have hl := log_reduction_error b hb.1
  rw [he,norm_mul]
  have hd : ‖approximation b-Complex.log z‖≤1/10^39 := (norm_sub_rev _ _).trans_le hl
  calc
    _ ≤ (3000000000:ℝ)*(1/10^39) := mul_le_mul hn hd (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num
lemma true_exp_factor (b t : ℝ) :
    Complex.exp (trueExponent b t)=RHBatch01ScaledApproximation.approximant (2*b)*
      (Real.exp (Real.pi*b/2):ℂ)*(Real.exp (-t^2/800):ℂ) := by
  unfold trueExponent RHBatch01ScaledApproximation.approximant
  have hz : (((2*b)/2:ℝ):ℂ)=(b:ℂ) := by congr 1;ring
  rw [hz]
  rw [Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  ring
lemma true_exp_norm (b t : ℝ) (hb : 1500000000≤b) :
    ‖Complex.exp (trueExponent b t)‖≤7 := by
  have hb0 : 0 < b := by linarith
  have hg := TaoFivePrimes.rh_high_height_scaled_gamma_bound.1 b
  have hs := RHBatch01ScaledApproximation.error_le (2*b) (by linarith)
  have hs' : ‖(Complex.Gamma (1/4+(b:ℂ)*I)-RHBatch01ScaledApproximation.approximant (2*b))*
      (Real.exp (Real.pi*b/2):ℂ)‖≤1 := by
    have hsmall : (96:ℝ)/(2*b)^3≤1 := by
      apply (div_le_one (by positivity)).mpr
      nlinarith [mul_nonneg hb0.le (sq_nonneg b)]
    apply le_trans _ hsmall
    convert hs using 1 <;> congr 4 <;> push_cast <;> ring
  have hΓ : ‖Complex.Gamma (1/4+(b:ℂ)*I)*(Real.exp (Real.pi*b/2):ℂ)‖≤6 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    convert hg using 1 <;> congr 2 <;> ring
  have ha : ‖RHBatch01ScaledApproximation.approximant (2*b)*(Real.exp (Real.pi*b/2):ℂ)‖≤7 := by
    have he : RHBatch01ScaledApproximation.approximant (2*b)*(Real.exp (Real.pi*b/2):ℂ)=
        Complex.Gamma (1/4+(b:ℂ)*I)*(Real.exp (Real.pi*b/2):ℂ)-
          (Complex.Gamma (1/4+(b:ℂ)*I)-RHBatch01ScaledApproximation.approximant (2*b))*
            (Real.exp (Real.pi*b/2):ℂ) := by ring
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [true_exp_factor,norm_mul]
  have hgauss : ‖(Real.exp (-t^2/800):ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  exact (mul_le_mul ha hgauss (norm_nonneg _) (by norm_num)).trans_eq (by ring)
end RHBatch01GammaElementary

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Complex
namespace RHBatch01GammaElementary
open RHBatch01StirlingLog RHBatch01ExpPerturbation
lemma elementary_gamma_error (b t : ℝ) (hb : 1500000000≤b ∧ b≤2000000000) :
    ‖Complex.Gamma (1/4+(b:ℂ)*I)*
      Complex.exp (((Real.pi*b/2-t^2/800:ℝ):ℂ))-
      Complex.exp ((realPart b t:ℂ)+(phasePart b:ℂ)*I)‖≤1/10^26 := by
  have hb0 : 0 < b := by linarith
  let f : ℂ := Complex.Gamma (1/4+(b:ℂ)*I)*
      Complex.exp (((Real.pi*b/2-t^2/800:ℝ):ℂ))
  have hst : ‖(Complex.Gamma (1/4+(b:ℂ)*I)-RHBatch01ScaledApproximation.approximant (2*b))*
      (Real.exp (Real.pi*b/2):ℂ)‖≤4/10^27 := by
    have h := RHBatch01ScaledApproximation.error_le (2*b) (by linarith)
    have hs : (96:ℝ)/(2*b)^3≤4/10^27 := by
      calc
        _ ≤ 96/(3000000000:ℝ)^3 := by gcongr;linarith
        _ ≤ _ := by norm_num
    apply le_trans _ hs
    convert h using 1 <;> congr 4 <;> push_cast <;> ring
  have hgauss : ‖(Real.exp (-t^2/800):ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  have hfactor : Complex.exp (((Real.pi*b/2-t^2/800:ℝ):ℂ))=
      (Real.exp (Real.pi*b/2):ℂ)*(Real.exp (-t^2/800):ℂ) := by
    rw [Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfirst : ‖f-Complex.exp (trueExponent b t)‖≤4/10^27 := by
    have he : f-Complex.exp (trueExponent b t)=
        ((Complex.Gamma (1/4+(b:ℂ)*I)-RHBatch01ScaledApproximation.approximant (2*b))*
          (Real.exp (Real.pi*b/2):ℂ))*(Real.exp (-t^2/800):ℂ) := by
      dsimp [f]
      rw [hfactor,true_exp_factor]
      ring
    rw [he,norm_mul]
    exact (mul_le_mul hst hgauss (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hd := exponent_error b t hb
  have hp := exp_error (trueExponent b t) (exponent b t) (hd.trans (by norm_num))
  have hsecond : ‖Complex.exp (trueExponent b t)-Complex.exp (exponent b t)‖≤42/10^30 := by
    apply hp.trans
    calc
      _ ≤ (2:ℝ)*7*(3/10^30) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (true_exp_norm b t hb.1) (by norm_num))
          hd (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  rw [←elementary_formula b t hb0]
  calc
    _ ≤ ‖f-Complex.exp (trueExponent b t)‖+
        ‖Complex.exp (trueExponent b t)-Complex.exp (exponent b t)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4/10^27+42/10^30 := add_le_add hfirst hsecond
    _ ≤ _ := by norm_num
end RHBatch01GammaElementary

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace RHBatch01LogData
lemma log_order_error (x y : ℝ) (hx : 1≤x) (hxy : x≤y) :
    0≤Real.log y-Real.log x ∧ Real.log y-Real.log x≤y-x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hx0 hxy)
  · rw [←Real.log_div hy0.ne' hx0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have he : y/x-1=(y-x)/x := by field_simp
    rw [he] at h
    exact h.trans (div_le_self (sub_nonneg.mpr hxy) hx)
lemma log_lipschitz (x y : ℝ) (hx : 1≤x) (hy : 1≤y) :
    |Real.log x-Real.log y|≤|x-y| := by
  rcases le_total x y with hxy|hyx
  · have h := log_order_error x y hx hxy
    rw [abs_sub_comm (Real.log x),abs_of_nonneg h.1,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h.2
  · have h := log_order_error y x hy hyx
    rw [abs_of_nonneg h.1,abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h.2
lemma log2pi_checked : 2*log2+rounded
    (RHBatch01PiSeed.numerator50-2*10^50) (RHBatch01PiSeed.numerator50+2*10^50) D=log2pi := by decide +kernel
lemma log2pi_error : |Real.log (2*Real.pi)-(log2pi:ℝ)/D|≤
    3*(1/(D:ℝ)+1/10^38)+1/10^50 := by
  let P : Nat := RHBatch01PiSeed.numerator50
  have hp : 3*10^50≤P ∧ P≤4*10^50 := by decide
  have hq : 0 < P+2*10^50 := by omega
  have hred : 3*(P-2*10^50)≤P+2*10^50 := by omega
  have h := log_rounded_error (P-2*10^50) (P+2*10^50) D hq (by decide) hred
  have he : (((P+2*10^50:Nat):ℝ)+(P-2*10^50:Nat))/
      (((P+2*10^50:Nat):ℝ)-(P-2*10^50:Nat))=(P:ℝ)/(2*10^50) := by
    rw [Nat.cast_sub (show 2*10^50≤P by omega)]
    push_cast
    norm_num
    ring
  rw [he] at h
  have hb : (P:ℝ)/10^50≤Real.pi ∧ Real.pi≤(P+1:ℝ)/10^50 := RHBatch01PiSeed.seed50
  have hpn : (3:ℝ)*10^50≤P := by exact_mod_cast hp.1
  have hL : |Real.log (Real.pi/2)-Real.log ((P:ℝ)/(2*10^50))|≤1/10^50 := by
    have hl := log_lipschitz (Real.pi/2) ((P:ℝ)/(2*10^50))
      (by linarith [Real.pi_gt_three]) (by apply (le_div_iff₀ (by norm_num : (0:ℝ)<2*10^50)).mpr;linarith)
    apply hl.trans
    rw [abs_of_nonneg (by linarith [hb.1] : 0≤Real.pi/2-(P:ℝ)/(2*10^50))]
    linarith [hb.2]
  have hl : Real.log (2*Real.pi)=2*Real.log 2+Real.log (Real.pi/2) := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_pos.ne',
      Real.log_div Real.pi_pos.ne' (by norm_num : (2:ℝ)≠0)]
    ring
  have hident : (log2pi:ℝ)/D=(2:ℝ)*(log2:ℝ)/D+
      (rounded (P-2*10^50) (P+2*10^50) D:ℝ)/D := by
    dsimp only [P]
    rw [←log2pi_checked]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [hl,hident]
  have herr : 2*Real.log 2+Real.log (Real.pi/2)-
      (2*(log2:ℝ)/D+(rounded (P-2*10^50) (P+2*10^50) D:ℝ)/D)=
      2*(Real.log 2-(log2:ℝ)/D)+
      (Real.log (Real.pi/2)-Real.log ((P:ℝ)/(2*10^50)))+
      (Real.log ((P:ℝ)/(2*10^50))-(rounded (P-2*10^50) (P+2*10^50) D:ℝ)/D) := by ring
  rw [herr]
  have h2 : |2*(Real.log 2-(log2:ℝ)/D)|≤2*(1/(D:ℝ)+1/10^38) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left log2_error (by norm_num)
  calc
    _ ≤ |2*(Real.log 2-(log2:ℝ)/D)+
        (Real.log (Real.pi/2)-Real.log ((P:ℝ)/(2*10^50)))|+
      |Real.log ((P:ℝ)/(2*10^50))-(rounded (P-2*10^50) (P+2*10^50) D:ℝ)/D| := abs_add_le _ _
    _ ≤ (2*(1/(D:ℝ)+1/10^38)+1/10^50)+(1/(D:ℝ)+1/10^38) :=
      add_le_add ((abs_add_le _ _).trans (add_le_add h2 hL)) h
    _ = _ := by ring
end RHBatch01LogData

set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01GammaDyadic
open RHBatch01StirlingLog RHBatch01GammaElementary RHBatch01ExpPerturbation
noncomputable def realFormula (b t L C : ℝ) : ℝ :=
  -L/4+C/2-5/(384*b^2)+1/(48*(b^2+1/16))-t^2/800
noncomputable def phaseFormula (b L p : ℝ) : ℝ :=
  b*(L-1)-p/8+3/(32*b)-1/(768*b^3)-b/(12*(b^2+1/16))
lemma realFormula_error (b t L C : ℝ) (hL : |Real.log b-L|≤1/10^36)
    (hC : |Real.log (2*Real.pi)-C|≤1/10^37) :
    |RHBatch01StirlingLog.realPart b t-realFormula b t L C|≤1/10^36 := by
  have he : RHBatch01StirlingLog.realPart b t-realFormula b t L C=
      -(Real.log b-L)/4+(Real.log (2*Real.pi)-C)/2 := by
    unfold RHBatch01StirlingLog.realPart realFormula;ring
  rw [he]
  calc
    _ ≤ |-(Real.log b-L)/4|+|(Real.log (2*Real.pi)-C)/2| := abs_add_le _ _
    _ = |Real.log b-L|/4+|Real.log (2*Real.pi)-C|/2 := by simp only [abs_div,abs_neg];norm_num
    _ ≤ (1/10^36)/4+(1/10^37)/2 := by gcongr
    _ ≤ _ := by norm_num
lemma phaseFormula_error (b L p : ℝ) (hb : 1500000000≤b ∧ b≤2000000000)
    (hL : |Real.log b-L|≤1/10^36) (hp : |Real.pi-p|≤1/10^50) :
    |phasePart b-phaseFormula b L p|≤3/10^27 := by
  have he : phasePart b-phaseFormula b L p=b*(Real.log b-L)-(Real.pi-p)/8 := by
    unfold phasePart phaseFormula;ring
  rw [he]
  calc
    _ ≤ |b*(Real.log b-L)|+|(Real.pi-p)/8| := abs_sub _ _
    _ = b*|Real.log b-L|+|Real.pi-p|/8 := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0≤b),abs_div];norm_num
    _ ≤ (2000000000:ℝ)*(1/10^36)+(1/10^50)/8 := by gcongr <;> exact hb.2
    _ ≤ _ := by norm_num
lemma elementary_exp_norm (b t : ℝ) (hb : 1500000000≤b ∧ b≤2000000000) :
    ‖Complex.exp ((RHBatch01StirlingLog.realPart b t:ℂ)+(phasePart b:ℂ)*I)‖≤8 := by
  have he := exponent_error b t hb
  have hp := exp_error (trueExponent b t) (exponent b t) (he.trans (by norm_num))
  have hn := true_exp_norm b t hb.1
  have hdiff : ‖Complex.exp (trueExponent b t)-Complex.exp (exponent b t)‖≤42/10^30 := by
    apply hp.trans
    calc
      _ ≤ (2:ℝ)*7*(3/10^30) := mul_le_mul
        (mul_le_mul_of_nonneg_left hn (by norm_num)) he (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  rw [←elementary_formula b t (by linarith)]
  have htriangle := norm_sub_le_norm_sub_add_norm_sub (Complex.exp (exponent b t))
    (Complex.exp (trueExponent b t)) 0
  simp only [sub_zero,norm_sub_rev (Complex.exp (exponent b t)) (Complex.exp (trueExponent b t))] at htriangle
  linarith
lemma rounded_exponent_error (b t L C p rr ii : ℝ)
    (hb : 1500000000≤b ∧ b≤2000000000)
    (hL : |Real.log b-L|≤1/10^36) (hC : |Real.log (2*Real.pi)-C|≤1/10^37)
    (hp : |Real.pi-p|≤1/10^50)
    (hr : |realFormula b t L C-rr|≤1/10^38)
    (hi : |phaseFormula b L p-ii|≤1/10^38) :
    ‖((rr:ℂ)+(ii:ℂ)*I)-((RHBatch01StirlingLog.realPart b t:ℂ)+(phasePart b:ℂ)*I)‖≤4/10^27 := by
  have hR := (abs_sub_le (RHBatch01StirlingLog.realPart b t) (realFormula b t L C) rr).trans
    (add_le_add (realFormula_error b t L C hL hC) hr)
  have hI := (abs_sub_le (phasePart b) (phaseFormula b L p) ii).trans
    (add_le_add (phaseFormula_error b L p hb hL hp) hi)
  have he : ((rr:ℂ)+(ii:ℂ)*I)-((RHBatch01StirlingLog.realPart b t:ℂ)+(phasePart b:ℂ)*I)=
      ((rr-RHBatch01StirlingLog.realPart b t:ℝ):ℂ)+((ii-phasePart b:ℝ):ℂ)*I := by push_cast;ring
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_sub_comm rr,abs_sub_comm ii]
  linarith
lemma gamma_rounded_exp_error (b t L C p rr ii : ℝ)
    (hb : 1500000000≤b ∧ b≤2000000000)
    (hL : |Real.log b-L|≤1/10^36) (hC : |Real.log (2*Real.pi)-C|≤1/10^37)
    (hp : |Real.pi-p|≤1/10^50)
    (hr : |realFormula b t L C-rr|≤1/10^38)
    (hi : |phaseFormula b L p-ii|≤1/10^38) :
    ‖Complex.Gamma (1/4+(b:ℂ)*I)*Complex.exp (((Real.pi*b/2-t^2/800:ℝ):ℂ))-
      Complex.exp ((rr:ℂ)+(ii:ℂ)*I)‖≤8/10^26 := by
  have hd := rounded_exponent_error b t L C p rr ii hb hL hC hp hr hi
  have he := exp_error ((RHBatch01StirlingLog.realPart b t:ℂ)+(phasePart b:ℂ)*I) ((rr:ℂ)+(ii:ℂ)*I)
    (hd.trans (by norm_num))
  have hexp : ‖Complex.exp ((RHBatch01StirlingLog.realPart b t:ℂ)+(phasePart b:ℂ)*I)-
      Complex.exp ((rr:ℂ)+(ii:ℂ)*I)‖≤64/10^27 := by
    apply he.trans
    calc
      _ ≤ (2:ℝ)*8*(4/10^27) := mul_le_mul
        (mul_le_mul_of_nonneg_left (elementary_exp_norm b t hb) (by norm_num)) hd (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (elementary_gamma_error b t hb) hexp)).trans (by norm_num)
end RHBatch01GammaDyadic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RHBatch01GammaArithmetic
open RHBatch01LogData RHBatch01GammaDyadic
noncomputable def realInput (bn : Nat) (n lb : Int) : Frac :=
  sum [(-lb+2*(log2pi:Int),4*D),(-160,3*bn^2),
    (256,3*(bn^2+256)),(-n*n,819200)]
noncomputable def phaseInput (bn : Nat) (lb : Int) : Frac :=
  sum [((bn:Int)*(lb-(D:Int)),64*D),(-(P:Int),8*10^50),
    (6,bn),(-1024,3*bn^3),(-16*(bn:Int),3*(bn^2+256))]
lemma realInput_positive (bn : Nat) (n lb : Int) (hb : 0 < bn) : 0 < (realInput bn n lb).2 := by
  apply denominator_positive
  simp only [List.forall_mem_cons,List.forall_mem_nil,Prod.snd]
  exact ⟨by unfold D;positivity,by positivity,by positivity,by norm_num,by simp⟩
lemma phaseInput_positive (bn : Nat) (lb : Int) (hb : 0 < bn) : 0 < (phaseInput bn lb).2 := by
  apply denominator_positive
  simp only [List.forall_mem_cons,List.forall_mem_nil,Prod.snd]
  exact ⟨by unfold D;positivity,by norm_num,hb,by positivity,by positivity,by simp⟩
lemma realInput_value (bn : Nat) (n lb : Int) (hb : 0 < bn) :
    value (realInput bn n lb)=realFormula ((bn:ℝ)/64) ((n:ℝ)/32)
      ((lb:ℝ)/D) ((log2pi:ℝ)/D) := by
  have hb' : (bn:ℝ)≠0 := by exact_mod_cast hb.ne'
  have hD : (D:ℝ)≠0 := by norm_num [D]
  unfold realInput
  rw [value_sum]
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value,
      Prod.fst,Prod.snd,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_natCast,Int.cast_ofNat,
      Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    unfold realFormula
    field_simp [hb',hD]
    ring
  · simp only [List.forall_mem_cons,List.forall_mem_nil,Prod.snd]
    exact ⟨by unfold D;positivity,by positivity,by positivity,by norm_num,by simp⟩
lemma phaseInput_value (bn : Nat) (lb : Int) (hb : 0 < bn) :
    value (phaseInput bn lb)=phaseFormula ((bn:ℝ)/64) ((lb:ℝ)/D) ((P:ℝ)/10^50) := by
  have hb' : (bn:ℝ)≠0 := by exact_mod_cast hb.ne'
  have hD : (D:ℝ)≠0 := by norm_num [D]
  unfold phaseInput
  rw [value_sum]
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value,
      Prod.fst,Prod.snd,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast,Int.cast_ofNat,
      Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    unfold phaseFormula
    field_simp [hb',hD]
    ring
  · simp only [List.forall_mem_cons,List.forall_mem_nil,Prod.snd]
    exact ⟨by unfold D;positivity,by norm_num,hb,by positivity,by positivity,by simp⟩
end RHBatch01GammaArithmetic

set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01GammaArithmetic
open RHBatch01LogData RHBatch01GammaDyadic
noncomputable def logInput (bn : Nat) : Int :=
  30*(RHBatch01LogData.log2:Int)+(rounded (bn-2^36) (bn+2^36) D:Int)
lemma logInput_error (bn : Nat) (hbn : 2^36≤bn ∧ bn≤2^37) :
    |Real.log ((bn:ℝ)/64)-(logInput bn:ℝ)/D|≤1/10^36 := by
  have h := RHBatch01LogData.logb_error bn hbn
  have he : (logInput bn:ℝ)=((30*RHBatch01LogData.log2+
      rounded (bn-2^36) (bn+2^36) D:Nat):ℝ) := by
    simp only [logInput,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [he]
  exact h.trans (by norm_num [D])
lemma logPiInput_error : |Real.log (2*Real.pi)-(log2pi:ℝ)/D|≤1/10^37 := by
  exact RHBatch01LogData.log2pi_error.trans (by norm_num [D])
lemma piInput_error : |Real.pi-(P:ℝ)/10^50|≤1/10^50 := by
  have h := RHBatch01PiSeed.seed50
  change |Real.pi-(RHBatch01PiSeed.numerator50:ℝ)/10^50|≤1/10^50
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  change Real.pi-(RHBatch01PiSeed.numerator50:ℝ)/10^50≤_
  linarith [h.2]
lemma gamma_input_error (bn : Nat) (n : Int)
    (hbn : 96000000000≤bn ∧ bn≤128000000000) :
    ‖Complex.Gamma (1/4+((bn:ℂ)/64)*I)*
      Complex.exp (((Real.pi*((bn:ℝ)/64)/2-((n:ℝ)/32)^2/800:ℝ):ℂ))-
      Complex.exp ((round (realInput bn n (logInput bn)):ℂ)/(D:ℂ)+
        ((round (phaseInput bn (logInput bn)):ℂ)/(D:ℂ))*I)‖≤8/10^26 := by
  have hb0 : 0 < bn := by omega
  have hb : 1500000000≤(bn:ℝ)/64 ∧ (bn:ℝ)/64≤2000000000 := by
    have hl : (96000000000:ℝ)≤bn := by exact_mod_cast hbn.1
    have hu : (bn:ℝ)≤128000000000 := by exact_mod_cast hbn.2
    constructor <;> linarith
  have hlog : 2^36≤bn ∧ bn≤2^37 := by omega
  have hr := rounding_error (realInput bn n (logInput bn)) (realInput_positive bn n _ hb0)
  have hi := rounding_error (phaseInput bn (logInput bn)) (phaseInput_positive bn _ hb0)
  rw [realInput_value bn n _ hb0] at hr
  rw [phaseInput_value bn _ hb0] at hi
  have hr' := hr.trans (by norm_num [D] : 1/(D:ℝ)≤1/10^38)
  have hi' := hi.trans (by norm_num [D] : 1/(D:ℝ)≤1/10^38)
  have h := gamma_rounded_exp_error ((bn:ℝ)/64) ((n:ℝ)/32)
    ((logInput bn:ℝ)/D) ((log2pi:ℝ)/D) ((P:ℝ)/10^50)
    ((round (realInput bn n (logInput bn)):ℝ)/D)
    ((round (phaseInput bn (logInput bn)):ℝ)/D) hb
    (logInput_error bn hlog) logPiInput_error piInput_error hr' hi'
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_intCast,
    Complex.ofReal_ofNat] using h
end RHBatch01GammaArithmetic

set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01GammaPhase
open RHBatch01ExpEnclosure
lemma periodic (y : ℝ) (k : Int) :
    Complex.exp (I*((y+2*Real.pi*(k:ℝ):ℝ):ℂ))=Complex.exp (I*(y:ℂ)) := by
  have he : I*((y+2*Real.pi*(k:ℝ):ℝ):ℂ)=
      I*(y:ℂ)+(k:ℂ)*(2*(Real.pi:ℂ)*I) := by push_cast;ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
lemma reduction_error (x y p : ℝ) (k : Int) (D : Nat) (hD : 0 < D)
    (hp : |p-Real.pi|≤1/10^50) (hk : |(k:ℝ)|≤10000000000)
    (hxy : |x-2*p*(k:ℝ)-y|≤8/(D:ℝ)) :
    ‖Complex.exp (I*(x:ℂ))-Complex.exp (I*(y:ℂ))‖≤8/(D:ℝ)+2/10^40 := by
  have hl := phase_lipschitz x (y+2*Real.pi*(k:ℝ))
  rw [periodic y k] at hl
  apply hl.trans
  have he : x-(y+2*Real.pi*(k:ℝ))=
      (x-2*p*(k:ℝ)-y)+2*(p-Real.pi)*(k:ℝ) := by ring
  rw [he]
  calc
    _ ≤ |x-2*p*(k:ℝ)-y|+|2*(p-Real.pi)*(k:ℝ)| := abs_add_le _ _
    _ = |x-2*p*(k:ℝ)-y|+2*|p-Real.pi| *|(k:ℝ)| := by rw [abs_mul,abs_mul];norm_num
    _ ≤ 8/(D:ℝ)+2*(1/10^50)*10000000000 := by gcongr
    _ = _ := by norm_num
lemma power8_error (a : ℂ) (y : ℝ) (ha : ‖a-Complex.exp (I*(y:ℂ))‖≤1/10^37) :
    ‖a^8-Complex.exp (I*((8*y:ℝ):ℂ))‖≤255/10^37 := by
  have hw : ‖Complex.exp (I*(y:ℂ))‖=1 := by
    simpa only [mul_comm] using Complex.norm_exp_I_mul_ofReal y
  have hn : ‖a‖≤2 := by
    have ht := norm_sub_le_norm_sub_add_norm_sub a (Complex.exp (I*(y:ℂ))) 0
    simp only [sub_zero,hw] at ht
    linarith
  have h := power_error a (Complex.exp (I*(y:ℂ))) (1/10^37) (by positivity) hn hw.le ha 8
  have he : Complex.exp (I*(y:ℂ))^8=Complex.exp (I*((8*y:ℝ):ℂ)) := by
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he] at h
  norm_num at h ⊢
  exact h
end RHBatch01GammaPhase

set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01ChirpSeed
open RHBatch01PiSeed RHBatch01DyadicRounding RHBatch01ExpEnclosure RHBatch01GenericExpHorner
noncomputable def point (N q D : Nat) : Nat := numerator50*q*D/(8*N*10^50)
lemma quantization_error (N q D : Nat) (hN : 0 < N) (hD : 0 < D) (hq : q≤N) :
    |Real.pi*(q:ℝ)/(8*(N:ℝ))-(point N q D:ℝ)/D|≤1/(D:ℝ)+1/10^50 := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hqr : (q:ℝ)≤N := by exact_mod_cast hq
  have hq0 : (0:ℝ)≤q := Nat.cast_nonneg q
  have hv : (q:ℝ)/(8*N)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have hs : |Real.pi-(numerator50:ℝ)/10^50|≤1/10^50 := by
    rw [abs_of_nonneg (by linarith [seed50.1])]
    linarith [seed50.2]
  have hp : |Real.pi*(q:ℝ)/(8*N)-(numerator50*q:Nat)/(8*N*10^50:Nat)|≤1/10^50 := by
    have he : Real.pi*(q:ℝ)/(8*N)-(numerator50*q:Nat)/(8*N*10^50:Nat)=
        (Real.pi-(numerator50:ℝ)/10^50)*((q:ℝ)/(8*N)) := by push_cast;ring
    rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(q:ℝ)/(8*N))]
    exact (mul_le_mul hs hv (by positivity) (by positivity)).trans_eq (by ring)
  have hr := scaled_rounding_error (numerator50*q) (8*N*10^50) D (by positivity) hD
  change |((numerator50*q:Nat):ℝ)/(8*N*10^50:Nat)-(point N q D:ℝ)/D|≤_ at hr
  calc
    _ ≤ |Real.pi*(q:ℝ)/(8*N)-(numerator50*q:Nat)/(8*N*10^50:Nat)|+
      |(numerator50*q:Nat)/(8*N*10^50:Nat)-(point N q D:ℝ)/D| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le_norm_sub_add_norm_sub
        (Real.pi*(q:ℝ)/(8*N)) ((numerator50*q:Nat)/(8*N*10^50:Nat):ℝ) ((point N q D:ℝ)/D)
    _ ≤ _ := (add_le_add hp hr).trans_eq (by ring)
end RHBatch01ChirpSeed

set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01GaussianIntegerPower
noncomputable def square (z : Int×Int) : Int×Int := (z.1*z.1-z.2*z.2,2*z.1*z.2)
noncomputable def value (z : Int×Int) : ℂ := (z.1:ℂ)+(z.2:ℂ)*I
lemma square_value (z : Int×Int) : value (square z)=(value z)^2 := by
  simp only [value,square,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring_nf
  simp only [I_sq]
  ring
lemma pow8_value (c s : Nat) : value (square (square (square ((c:Int),(s:Int)))))=
    ((c:ℂ)+(s:ℂ)*I)^8 := by
  rw [square_value,square_value,square_value]
  simp only [value,Int.cast_natCast]
  ring
lemma rounded8_error (c s D S : Nat) (hD : 0 < D) (hS : 0 < S) :
    let w := square (square (square ((c:Int),(s:Int))))
    ‖(((c:ℂ)+(s:ℂ)*I)/(D:ℂ))^8-
      (((w.1*(S:Int)/(D:Int)^8:Int):ℂ)+
        ((w.2*(S:Int)/(D:Int)^8:Int):ℂ)*I)/(S:ℂ)‖≤2/(S:ℝ) := by
  intro w
  have h := RHBatch01DyadicRounding.int_complex_rounding_error w.1 w.2 (D^8) S (by positivity) hS
  have hw : value w=((c:ℂ)+(s:ℂ)*I)^8 := pow8_value c s
  simp only [Nat.cast_pow] at h
  change ‖value w/(D:ℂ)^8-_‖≤_ at h
  rw [hw,←div_pow] at h
  exact h
end RHBatch01GaussianIntegerPower

set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01ChirpPairEnclosure
open RHBatch01ChirpSeed RHBatch01ExpEnclosure RHBatch01GenericExpHorner RHBatch01GaussianIntegerPower
lemma cos_guard (D d : Nat)
    (hc : 0 < (cosNumerator D d*D/denominator D)) :
    d^2*horner (cn D) (d^4)≤horner (cp D) (d^4) := by
  have hp : 0 < cosNumerator D d := by
    by_contra h
    have hz := Nat.eq_zero_of_not_pos h
    rw [hz] at hc
    simp at hc
  exact (Nat.sub_pos_iff_lt.mp hp).le
lemma sin_guard (D d : Nat)
    (hs : d=0 ∨ 0 < (sinNumerator D d*D/denominator D)) :
    d^2*horner (sn D) (d^4)≤horner (sp D) (d^4) := by
  rcases hs with rfl|hs
  · simp
  · have hp : 0 < horner (sp D) (d^4)-d^2*horner (sn D) (d^4) := by
      by_contra h
      have hz := Nat.eq_zero_of_not_pos h
      simp only [sinNumerator,hz,mul_zero,zero_mul,Nat.zero_div] at hs
      omega
    exact (Nat.sub_pos_iff_lt.mp hp).le
lemma small_phase_error (N q : Nat) (hN : 0 < N) (hq : q≤N)
    (hd : 2*point N q (2^112)≤2^112)
    (hc : 0 < (cosNumerator (2^112) (point N q (2^112))*(2^112)/denominator (2^112)))
    (hs : point N q (2^112)=0 ∨
      0 < (sinNumerator (2^112) (point N q (2^112))*(2^112)/denominator (2^112))) :
    ‖approximation (2^112) (point N q (2^112))-
      Complex.exp (I*((Real.pi*(q:ℝ)/(8*(N:ℝ)):ℝ):ℂ))‖≤1/10^32 := by
  let d := point N q (2^112)
  let θ := Real.pi*(q:ℝ)/(8*(N:ℝ))
  have h0 := enclosure (2^112) d (by norm_num) hd (cos_guard _ _ hc) (sin_guard _ _ hs)
  have h1 := quantization_error N q (2^112) hN (by norm_num) hq
  have h2 := phase_lipschitz ((d:ℝ)/(2:ℝ)^112) θ
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h0 h1
  have he : Complex.exp (((d:ℂ)/(2:ℂ)^112)*I)=
      Complex.exp (I*(((d:ℝ)/(2:ℝ)^112:ℝ):ℂ)) := by congr 1;push_cast;ring
  rw [he] at h0
  rw [abs_sub_comm] at h2
  have h3 := h2.trans h1
  calc
    _ ≤ ‖approximation (2^112) d-Complex.exp (I*(((d:ℝ)/(2:ℝ)^112:ℝ):ℂ))‖+
      ‖Complex.exp (I*(((d:ℝ)/(2:ℝ)^112:ℝ):ℂ))-Complex.exp (I*(θ:ℂ))‖ := by
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2/(2:ℝ)^112+1/10^40)+(1/(2:ℝ)^112+1/10^50) := add_le_add h0 h3
    _ ≤ _ := by norm_num
lemma phase_power_error (N q : Nat) (a : ℂ) (hN : 0 < N)
    (ha : ‖a-Complex.exp (I*((Real.pi*(q:ℝ)/(8*(N:ℝ)):ℝ):ℂ))‖≤1/10^32) :
    ‖a^8-Complex.exp (I*((Real.pi*(q:ℝ)/(N:ℝ):ℝ):ℂ))‖≤255/10^32 := by
  let w := Complex.exp (I*((Real.pi*(q:ℝ)/(8*(N:ℝ)):ℝ):ℂ))
  have hw : ‖w‖=1 := by
    dsimp [w]
    rw [Complex.norm_exp,mul_re,I_re,I_im,ofReal_re,ofReal_im]
    norm_num
  have hn : ‖a‖≤2 := by
    have he := norm_sub_le_norm_sub_add_norm_sub a w 0
    simp only [sub_zero,hw] at he
    linarith
  have hp := power_error a w (1/10^32) (by positivity) hn hw.le ha 8
  have he : w^8=Complex.exp (I*((Real.pi*(q:ℝ)/(N:ℝ):ℝ):ℂ)) := by
    dsimp [w]
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he] at hp
  norm_num at hp ⊢
  exact hp
end RHBatch01ChirpPairEnclosure

set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
open scoped ComplexConjugate
namespace RHBatch01SignedPhase
noncomputable def sign (neg : Bool) (z : ℂ) : ℂ := if neg then conj z else z
noncomputable def angle (neg : Bool) (x : ℝ) : ℝ := if neg then -x else x
lemma sign_exp (neg : Bool) (x : ℝ) :
    sign neg (Complex.exp (I*(x:ℂ)))=Complex.exp (I*(angle neg x:ℂ)) := by
  cases neg
  · rfl
  · simp only [sign,angle,Bool.false_eq_true,if_false,Bool.true_eq,if_true]
    rw [←Complex.exp_conj]
    congr 1
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
    ring
lemma sign_error (neg : Bool) (a b : ℂ) : ‖sign neg a-sign neg b‖=‖a-b‖ := by
  cases neg
  · rfl
  · simp only [sign,Bool.true_eq,if_true,←map_sub,Complex.norm_conj]
lemma signed_power_error (neg : Bool) (a : ℂ) (x : ℝ)
    (ha : ‖a-Complex.exp (I*(x:ℂ))‖≤1/10^37) :
    ‖sign neg (a^8)-Complex.exp (I*(angle neg (8*x):ℂ))‖≤255/10^37 := by
  rw [←sign_exp,sign_error]
  exact RHBatch01GammaPhase.power8_error a x ha
lemma small_phase_error (d : Nat) (hd : 2*d≤2^128)
    (hc : 0 < (RHBatch01ExpEnclosure.cosNumerator (2^128) d*(2^128)/RHBatch01ExpEnclosure.denominator (2^128)))
    (hs : d=0 ∨ 0 < (RHBatch01ExpEnclosure.sinNumerator (2^128) d*(2^128)/RHBatch01ExpEnclosure.denominator (2^128))) :
    ‖RHBatch01ExpEnclosure.approximation (2^128) d-
      Complex.exp (I*(((d:ℝ)/(2:ℝ)^128:ℝ):ℂ))‖≤1/10^37 := by
  have h := RHBatch01ExpEnclosure.enclosure (2^128) d (by norm_num) hd
    (RHBatch01ChirpPairEnclosure.cos_guard _ _ hc) (RHBatch01ChirpPairEnclosure.sin_guard _ _ hs)
  have he : ((d:ℂ)/((2^128:Nat):ℂ))*I=I*(((d:ℝ)/(2:ℝ)^128:ℝ):ℂ) := by push_cast;ring
  rw [he] at h
  exact h.trans (by norm_num)
end RHBatch01SignedPhase

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace RHBatch01PhaseQuantization
open RHBatch01DyadicRounding
lemma floor_scaled_error (a b D : Nat) (hb : 0 < b) (hD : 0 < D) :
    |(a:ℝ)/(D:ℝ)-(b:ℝ)*(a/b:Nat)/(D:ℝ)|≤(b:ℝ)/(D:ℝ) := by
  have hb' : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  have he : (a:ℝ)/(D:ℝ)-(b:ℝ)*(a/b:Nat)/(D:ℝ)=
      ((b:ℝ)/(D:ℝ))*((a:ℝ)/(b:ℝ)-(a/b:Nat)) := by field_simp
  rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(b:ℝ)/(D:ℝ))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (nat_division_error a b hb)
    (by positivity : (0:ℝ)≤(b:ℝ)/(D:ℝ))
lemma signed_error (a : Int) (Q D : Nat) (hQ : 0 < Q) (hD : 0 < D) :
    |(a:ℝ)/((D:ℝ)*(Q:ℝ))-
      (if a<0 then -(8:ℝ) else 8)*(a.natAbs/(8*Q):Nat)/(D:ℝ)|≤8/(D:ℝ) := by
  have hQ' : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
  have habs : (a.natAbs:ℝ)=|(a:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  have h := floor_scaled_error a.natAbs (8*Q) (D*Q) (by positivity) (by positivity)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h
  have hright : (8*(Q:ℝ))/((D:ℝ)*(Q:ℝ))=8/(D:ℝ) := by field_simp
  rw [hright,habs] at h
  by_cases hn : a<0
  · have hn' : (a:ℝ)<0 := by exact_mod_cast hn
    rw [if_pos hn]
    rw [abs_of_neg hn'] at h
    have he : (a:ℝ)/((D:ℝ)*(Q:ℝ))-(-8)*(a.natAbs/(8*Q):Nat)/(D:ℝ)=
        -((-(a:ℝ))/((D:ℝ)*(Q:ℝ))-(8*(Q:ℝ))*(a.natAbs/(8*Q):Nat)/((D:ℝ)*(Q:ℝ))) := by field_simp;ring
    rw [he,abs_neg]
    exact h
  · have hn' : (0:ℝ)≤a := by exact_mod_cast (le_of_not_gt hn)
    rw [if_neg hn]
    rw [abs_of_nonneg hn'] at h
    have he : (8*(Q:ℝ))*(a.natAbs/(8*Q):Nat)/((D:ℝ)*(Q:ℝ))=
        8*(a.natAbs/(8*Q):Nat)/(D:ℝ) := by field_simp
    rw [he] at h
    exact h
end RHBatch01PhaseQuantization

set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01GammaPhaseTarget
open RHBatch01SignedPhase RHBatch01GammaArithmetic RHBatch01LogData
noncomputable def residual (ii k : Int) : Int := ii*10^50-2*(P:Int)*k*(D:Int)
noncomputable def input (ii k : Int) : Nat := (residual ii k).natAbs/(8*10^50)
noncomputable def negative (ii k : Int) : Bool := decide (residual ii k<0)
lemma quantization (ii k : Int) :
    |(ii:ℝ)/(D:ℝ)-2*((P:ℝ)/10^50)*(k:ℝ)-
      angle (negative ii k) (8*(input ii k:ℝ)/(D:ℝ))|≤8/(D:ℝ) := by
  have h := RHBatch01PhaseQuantization.signed_error (residual ii k) (10^50) D (by norm_num) (by decide)
  have he : (residual ii k:ℝ)/((D:ℝ)*(10^50:Nat))=
      (ii:ℝ)/(D:ℝ)-2*((P:ℝ)/10^50)*(k:ℝ) := by
    unfold residual
    push_cast
    field_simp [show (D:ℝ)≠0 by norm_num [D]]
    ring
  have ha : (if residual ii k<0 then -(8:ℝ) else 8)*
      ((residual ii k).natAbs/(8*10^50):Nat)/(D:ℝ)=
      angle (negative ii k) (8*(input ii k:ℝ)/(D:ℝ)) := by
    unfold angle negative input
    by_cases hn : residual ii k<0 <;> simp only [hn,decide_true,decide_false,Bool.false_eq_true,Bool.true_eq,if_true,if_false] <;> ring
  rw [he,ha] at h
  exact h
lemma target_error (ii k : Int) (hk : |(k:ℝ)|≤10000000000)
    (hd : 2*input ii k≤2^128)
    (hc : 0 < (RHBatch01ExpEnclosure.cosNumerator (2^128) (input ii k)*(2^128)/RHBatch01ExpEnclosure.denominator (2^128)))
    (hs : input ii k=0 ∨ 0 < (RHBatch01ExpEnclosure.sinNumerator (2^128) (input ii k)*(2^128)/RHBatch01ExpEnclosure.denominator (2^128))) :
    ‖sign (negative ii k) (RHBatch01ExpEnclosure.approximation (2^128) (input ii k))^8-
      Complex.exp (I*((ii:ℂ)/(D:ℂ)))‖≤3/10^35 := by
  let d := input ii k
  have h0 := small_phase_error d hd hc hs
  have h1 := signed_power_error (negative ii k) (RHBatch01ExpEnclosure.approximation (2^128) d)
    ((d:ℝ)/(2:ℝ)^128) h0
  have hsPow : sign (negative ii k) (RHBatch01ExpEnclosure.approximation (2^128) d)^8=
      sign (negative ii k) ((RHBatch01ExpEnclosure.approximation (2^128) d)^8) := by
    cases negative ii k <;> simp [sign,map_pow]
  rw [hsPow]
  have ha : 8*((d:ℝ)/(2:ℝ)^128)=8*(d:ℝ)/(D:ℝ) := by simp only [D,Nat.cast_pow,Nat.cast_ofNat];ring
  rw [ha] at h1
  have hp : |(P:ℝ)/10^50-Real.pi|≤1/10^50 := by
    rw [abs_sub_comm]
    exact piInput_error
  have h2 := RHBatch01GammaPhase.reduction_error ((ii:ℝ)/(D:ℝ))
    (angle (negative ii k) (8*(d:ℝ)/(D:ℝ))) ((P:ℝ)/10^50) k D (by decide) hp hk (quantization ii k)
  simp only [Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast] at h2
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h1 ((norm_sub_rev _ _).trans_le h2))).trans (by norm_num [D])
end RHBatch01GammaPhaseTarget

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace RHBatch01FixedPoint
open Complex RHBatch01DyadicRounding RHBatch01ExpPerturbation
noncomputable def step (D a : Nat) : Nat := a*a/D
noncomputable def iter (D : Nat) (a : Nat) : Nat→Nat
  | 0 => a
  | n+1 => step D (iter D a n)
lemma step_round (D a : Nat) (hD : 0 < D) :
    ‖((step D a:ℂ)/(D:ℂ))-((a:ℂ)/(D:ℂ))^2‖≤1/(D:ℝ) := by
  have h := scaled_rounding_error (a*a) (D*D) D (by positivity) hD
  have hi : a*a*D/(D*D)=a*a/D := by
    rw [show a*a*D=D*(a*a) by ring,show D*D=D*D by rfl,Nat.mul_div_mul_left _ _ hD]
  rw [hi] at h
  simpa only [step,div_pow,pow_two,←Complex.ofReal_natCast,←Complex.ofReal_mul,
    ←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,Nat.cast_mul,div_mul_div_comm] using h
lemma iteration_error (D a : Nat) (hD : 0 < D) (w : ℂ) (hw : ‖w‖≤1)
    (ε : ℝ) (hε : 1/(D:ℝ)≤ε) (he : ‖(a:ℂ)/(D:ℂ)-w‖≤ε)
    (n : Nat) (hn : (4:ℝ)^n*ε≤1) :
    ‖(iter D a n:ℂ)/(D:ℂ)-w^(2^n)‖≤(4:ℝ)^n*ε := by
  have hε0 : 0≤ε := le_trans (by positivity) hε
  induction n with
  | zero => simpa [iter] using he
  | succ n ih =>
    have hp : (4:ℝ)^n*ε≤1 := by
      have hm : (4:ℝ)^n≤4^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact (mul_le_mul_of_nonneg_right hm hε0).trans hn
    have hx := ih hp
    have hw' : ‖w^(2^n)‖≤1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hw
    have hs := square_error ((iter D a n:ℂ)/(D:ℂ)) (w^(2^n)) ((4:ℝ)^n*ε)
      ⟨by positivity,hp⟩ hw' hx
    have hr := step_round D (iter D a n) hD
    have hsmall : 1/(D:ℝ)≤(4:ℝ)^n*ε :=
      hε.trans (le_mul_of_one_le_left hε0 (one_le_pow₀ (by norm_num)))
    calc
      _ = ‖(step D (iter D a n):ℂ)/(D:ℂ)-(w^(2^n))^2‖ := by
        rw [iter,show (2:Nat)^(n+1)=2^n*2 by rw [pow_succ],pow_mul]
      _ ≤ ‖(step D (iter D a n):ℂ)/(D:ℂ)-((iter D a n:ℂ)/(D:ℂ))^2‖+
          ‖((iter D a n:ℂ)/(D:ℂ))^2-(w^(2^n))^2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1/(D:ℝ)+3*((4:ℝ)^n*ε) := add_le_add hr hs
      _ ≤ (4:ℝ)^n*ε+3*((4:ℝ)^n*ε) := add_le_add_left hsmall _
      _ = _ := by rw [pow_succ];ring
end RHBatch01FixedPoint

set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01GammaAmplitude
open RHBatch01GenericExpHorner RHBatch01NegativeExp RHBatch01FixedPoint
lemma amplitude_error (d : Nat) (hd : 2*d≤2^128)
    (hp : d*horner (en (2^128)) (d^2)≤horner (ep (2^128)) (d^2)) :
    ‖(iter (2^128) (seed (2^128) d) 8:ℂ)/(2:ℂ)^128-
      Complex.exp ((-256*(d:ℝ)/(2:ℝ)^128:ℝ):ℂ)‖≤1/10^32 := by
  let D : Nat := 2^128
  let w : ℂ := Complex.exp (-(d:ℂ)/(D:ℂ))
  have hw : ‖w‖≤1 := by
    dsimp only [w]
    have hex : -(d:ℂ)/(D:ℂ)=((-(d:ℝ)/(D:ℝ):ℝ):ℂ) := by push_cast;rfl
    rw [hex,Complex.norm_exp,Complex.ofReal_re]
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by positivity)
  have he := enclosure D d (by norm_num [D]) hd hp
  have h := iteration_error D (seed D d) (by norm_num [D]) w hw
    (1/(D:ℝ)+1/10^40) (by norm_num [D]) he 8 (by norm_num [D])
  have hh : w^((2:Nat)^8)=Complex.exp ((-256*(d:ℝ)/(D:ℝ):ℝ):ℂ) := by
    dsimp only [w]
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    norm_num
    ring
  rw [hh] at h
  have h' := h.trans (by norm_num [D] : (4:ℝ)^8*(1/(D:ℝ)+1/10^40)≤1/10^32)
  simpa only [D,Nat.cast_pow,Nat.cast_ofNat] using h'
end RHBatch01GammaAmplitude

set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01GammaAmplitude
open RHBatch01GenericExpHorner RHBatch01NegativeExp RHBatch01FixedPoint RHBatch01ExpPerturbation
lemma target_error (rr : Int) (hr : rr≤0) (d : Nat)
    (heq : d=(-rr).toNat/256) (hd : 2*d≤2^128)
    (hp : d*horner (en (2^128)) (d^2)≤horner (ep (2^128)) (d^2)) :
    ‖(iter (2^128) (seed (2^128) d) 8:ℂ)/(2:ℂ)^128-
      Complex.exp ((rr:ℂ)/(2:ℂ)^128)‖≤2/10^32 := by
  have hnat : ((-rr).toNat:ℝ)=-(rr:ℝ) := by
    have he := Int.toNat_of_nonneg (show (0:Int)≤-rr by omega)
    exact_mod_cast he
  have h := RHBatch01PhaseQuantization.floor_scaled_error (-rr).toNat 256 (2^128) (by norm_num) (by norm_num)
  rw [←heq,hnat] at h
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  have hdif : |(rr:ℝ)/(2:ℝ)^128-(-256*(d:ℝ)/(2:ℝ)^128)|≤256/(2:ℝ)^128 := by
    convert h using 1
    rw [←abs_neg]
    congr 1
    ring
  have hex : ‖Complex.exp ((rr:ℂ)/(2:ℂ)^128)‖≤1 := by
    have he : (rr:ℂ)/(2:ℂ)^128=(((rr:ℝ)/(2:ℝ)^128:ℝ):ℂ) := by push_cast;rfl
    rw [he,Complex.norm_exp,Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hr) (by positivity))
  have hc : ‖((-256*(d:ℝ)/(2:ℝ)^128:ℝ):ℂ)-(rr:ℂ)/(2:ℂ)^128‖≤256/(2:ℝ)^128 := by
    have he : ((-256*(d:ℝ)/(2:ℝ)^128:ℝ):ℂ)-(rr:ℂ)/(2:ℂ)^128=
        ((-256*(d:ℝ)/(2:ℝ)^128-(rr:ℝ)/(2:ℝ)^128:ℝ):ℂ) := by push_cast;rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact hdif
  have hh := exp_error ((rr:ℂ)/(2:ℂ)^128) (((-256*(d:ℝ)/(2:ℝ)^128:ℝ):ℂ)) (hc.trans (by norm_num))
  have hb : ‖Complex.exp ((rr:ℂ)/(2:ℂ)^128)-
      Complex.exp ((-256*(d:ℝ)/(2:ℝ)^128:ℝ):ℂ)‖≤512/(2:ℝ)^128 := by
    apply hh.trans
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hex (by norm_num)) hc (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (amplitude_error d hd hp) ((norm_sub_rev _ _).trans_le hb))).trans (by norm_num)
end RHBatch01GammaAmplitude

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace RHBatch01GammaArithmetic
open RHBatch01LogData RHBatch01ExpEnclosure RHBatch01FixedPoint
noncomputable def sampleIndex (i : Nat) : Int := (i:Int)-8192
noncomputable def sampleNumerator (i : Nat) : Nat := (3289999808*32+sampleIndex i).toNat
lemma realPart_eq (i : Nat) : (compute i).realPart=
    round (realInput (sampleNumerator i) (sampleIndex i) (logInput (sampleNumerator i))) := rfl
lemma phase_eq (i : Nat) : (compute i).phase=
    round (phaseInput (sampleNumerator i) (logInput (sampleNumerator i))) := rfl
lemma phaseInput_eq (i : Nat) : (compute i).phaseInput=
    RHBatch01GammaPhaseTarget.input (compute i).phase (compute i).period := rfl
lemma negative_eq (i : Nat) : (compute i).negative=
    RHBatch01GammaPhaseTarget.negative (compute i).phase (compute i).period := rfl
lemma expInput_eq (i : Nat) : (compute i).expInput=(-(compute i).realPart).toNat/256 := rfl
lemma expSeed_eq (i : Nat) : (compute i).expSeed=RHBatch01NegativeExp.seed D (compute i).expInput := rfl
lemma phaseCS_eq (d : Nat) : phaseCS d=
    (cosNumerator D d*D/RHBatch01ExpEnclosure.denominator D,sinNumerator D d*D/RHBatch01ExpEnclosure.denominator D) := by
  unfold phaseCS cosNumerator sinNumerator RHBatch01ExpEnclosure.denominator
  rw [show Nat.factorial 31=8222838654177922817725562880000000 by norm_num]
lemma cos_eq (i : Nat) : (compute i).cos=cosNumerator D (compute i).phaseInput*D/RHBatch01ExpEnclosure.denominator D := by
  change (phaseCS (compute i).phaseInput).1=_
  rw [phaseCS_eq]
lemma sin_eq (i : Nat) : (compute i).sin=sinNumerator D (compute i).phaseInput*D/RHBatch01ExpEnclosure.denominator D := by
  change (phaseCS (compute i).phaseInput).2=_
  rw [phaseCS_eq]
lemma range_iteration (D a n : Nat) :
    (List.range n).foldl (fun z _ => z*z/D) a=iter D a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    rfl
lemma amplitude_eq (i : Nat) : (compute i).amplitude=
    iter D (RHBatch01NegativeExp.seed D (compute i).expInput) 8 := by
  change (List.range 8).foldl (fun z _ => z*z/D) (compute i).expSeed=_
  rw [range_iteration,expSeed_eq]
lemma exp_guard (D d : Nat) (h : 0 < RHBatch01NegativeExp.seed D d) :
    d*RHBatch01GenericExpHorner.horner (RHBatch01NegativeExp.en D) (d^2)≤
      RHBatch01GenericExpHorner.horner (RHBatch01NegativeExp.ep D) (d^2) := by
  have hpos : 0 < RHBatch01NegativeExp.numerator D d := by
    by_contra hn
    have hz := Nat.eq_zero_of_not_pos hn
    simp only [RHBatch01NegativeExp.seed,hz,zero_mul,Nat.zero_div] at h
    omega
  exact (Nat.sub_pos_iff_lt.mp hpos).le
lemma numerator_bounds (i : Nat) (hi : i<16384) :
    96000000000≤ sampleNumerator i ∧ sampleNumerator i≤128000000000 := by
  unfold sampleNumerator sampleIndex
  omega
end RHBatch01GammaArithmetic

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 1000000

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 1000000

set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01GammaPolynomial
open RHBatch01ExpPerturbation RHBatch01GammaArithmetic RHBatch01LogData
lemma product_exp_error (amp ph : ℂ) (rr ii : ℝ) (hr : rr≤0)
    (ha : ‖amp-Complex.exp (rr:ℂ)‖≤2/10^32)
    (hp : ‖ph-Complex.exp (I*(ii:ℂ))‖≤3/10^35) :
    ‖amp*ph-Complex.exp ((rr:ℂ)+(ii:ℂ)*I)‖≤5/10^32 := by
  have hn : ‖Complex.exp (rr:ℂ)‖≤1 := by
    rw [Complex.norm_exp,Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr hr
  have hph : ‖ph‖≤2 := by
    have h := norm_sub_le_norm_sub_add_norm_sub ph (Complex.exp (I*(ii:ℂ))) 0
    have he : ‖Complex.exp (I*(ii:ℂ))‖=1 := by
      simpa only [mul_comm] using Complex.norm_exp_I_mul_ofReal ii
    simp only [sub_zero,he] at h
    linarith
  rw [show (rr:ℂ)+(ii:ℂ)*I=(rr:ℂ)+I*(ii:ℂ) by ring,Complex.exp_add]
  have he : amp*ph-Complex.exp (rr:ℂ)*Complex.exp (I*(ii:ℂ))=
      (amp-Complex.exp (rr:ℂ))*ph+Complex.exp (rr:ℂ)*(ph-Complex.exp (I*(ii:ℂ))) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul ha hph (norm_nonneg _) (by positivity))
    (mul_le_mul hn hp (norm_nonneg _) (by norm_num))).trans (by norm_num)
lemma full_gamma_error (bn : Nat) (n : Int) (amp ph : ℂ)
    (hbn : 96000000000≤bn ∧ bn≤128000000000)
    (hr : (round (realInput bn n (logInput bn)):ℝ)/D≤0)
    (ha : ‖amp-Complex.exp ((round (realInput bn n (logInput bn)):ℂ)/(D:ℂ))‖≤2/10^32)
    (hp : ‖ph-Complex.exp (I*((round (phaseInput bn (logInput bn)):ℂ)/(D:ℂ)))‖≤3/10^35) :
    ‖Complex.Gamma (1/4+((bn:ℂ)/64)*I)*
      Complex.exp (((Real.pi*((bn:ℝ)/64)/2-((n:ℝ)/32)^2/800:ℝ):ℂ))-amp*ph‖≤1/10^25 := by
  have h1 := gamma_input_error bn n hbn
  have h2 := product_exp_error amp ph
    ((round (realInput bn n (logInput bn)):ℝ)/D)
    ((round (phaseInput bn (logInput bn)):ℝ)/D) hr
    (by simpa only [Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast] using ha)
    (by simpa only [Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast] using hp)
  simp only [Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast] at h2
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h1 ((norm_sub_rev _ _).trans_le h2))).trans (by norm_num)
end RHBatch01GammaPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000
open Complex
namespace RHBatch01GammaAllSamples
open RHBatch01GammaArithmetic RHBatch01LogData RHBatch01SignedPhase
noncomputable def raw (i : Nat) : ℂ :=
  ((compute i).amplitude:ℂ)/(D:ℂ)*
    sign (compute i).negative (RHBatch01ExpEnclosure.approximation D (compute i).phaseInput)^8
lemma enclosure (i : Nat) (hi : i<16384)
    (hg : RHBatch01GammaGuards.guard (RHBatch01GammaArithmetic.compute i)=true) :
    ‖Complex.Gamma (1/4+((sampleNumerator i:ℂ)/64)*I)*
      Complex.exp (((Real.pi*((sampleNumerator i:ℝ)/64)/2-((sampleIndex i:ℝ)/32)^2/800:ℝ):ℂ))-
      raw i‖≤1/10^25 := by
  simp only [RHBatch01GammaGuards.guard,decide_eq_true_eq] at hg
  rcases hg with ⟨hr,_,hk,hPhase,hExp,hcos,hsin,hSeed,_,_⟩
  have hki : |((compute i).period:ℝ)|≤10000000000 := by
    have h : ((compute i).period.natAbs:ℝ)≤10000000000 := by exact_mod_cast hk
    simpa only [Nat.cast_natAbs,Int.cast_abs] using h
  have hneg := exp_guard D (compute i).expInput (by rw [←expSeed_eq];exact hSeed)
  have ha := RHBatch01GammaAmplitude.target_error (compute i).realPart hr (compute i).expInput
    (expInput_eq i) hExp hneg
  rw [RHBatch01GammaArithmetic.cos_eq] at hcos
  rw [RHBatch01GammaArithmetic.sin_eq] at hsin
  have hp := RHBatch01GammaPhaseTarget.target_error (compute i).phase (compute i).period hki
    (by simpa only [←phaseInput_eq i,D] using hPhase)
    (by simpa only [←phaseInput_eq i,D] using hcos)
    (by simpa only [←phaseInput_eq i,D] using hsin)
  simp only [←phaseInput_eq i,←negative_eq i] at hp
  have hrr : (round (realInput (sampleNumerator i) (sampleIndex i) (logInput (sampleNumerator i))):ℝ)/D≤0 := by
    rw [←realPart_eq]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hr) (by norm_num [D])
  have ha' : ‖((compute i).amplitude:ℂ)/(D:ℂ)-
      Complex.exp ((round (realInput (sampleNumerator i) (sampleIndex i) (logInput (sampleNumerator i))):ℂ)/(D:ℂ))‖≤2/10^32 := by
    rw [←realPart_eq]
    rw [amplitude_eq i]
    simpa only [D,Nat.cast_pow,Nat.cast_ofNat] using ha
  have hp' : ‖sign (compute i).negative (RHBatch01ExpEnclosure.approximation D (compute i).phaseInput)^8-
      Complex.exp (I*((round (phaseInput (sampleNumerator i) (logInput (sampleNumerator i))):ℂ)/(D:ℂ)))‖≤3/10^35 := by
    rw [←phase_eq]
    exact hp
  exact RHBatch01GammaPolynomial.full_gamma_error (sampleNumerator i) (sampleIndex i)
    (((compute i).amplitude:ℂ)/(D:ℂ))
    (sign (compute i).negative (RHBatch01ExpEnclosure.approximation D (compute i).phaseInput)^8)
    (numerator_bounds i hi) hrr ha' hp'
end RHBatch01GammaAllSamples


end

section
set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01DyadicRounding
end RHBatch01DyadicRounding

end

section
set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01DyadicRounding
end RHBatch01DyadicRounding

end

section
set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01GaussianIntegerPower
end RHBatch01GaussianIntegerPower

end

section
set_option autoImplicit false
set_option maxHeartbeats 0
open Complex CauSeq Finset
namespace RHBatch01Taylor
end RHBatch01Taylor

end

section
set_option autoImplicit false
set_option maxHeartbeats 0
open Complex MeasureTheory Set
open scoped FourierTransform Topology
namespace RHBatch01GammaFourier
noncomputable def logKernel (s : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-(Real.exp y:ℂ)+s*(y:ℂ))
lemma gamma_log_integral (s : ℂ) (hs : 0<s.re) :
    Complex.Gamma s=∫ y : ℝ, logKernel s y := by
  rw [Complex.Gamma_eq_integral hs,Complex.GammaIntegral]
  have hi := integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ (fun y (_ : y ∈ (Set.univ: Set ℝ)) => (Real.hasDerivAt_exp y).hasDerivWithinAt)
    (fun x _ y _ h => Real.exp_injective h)
    (fun u : ℝ => (Real.exp (-u):ℂ)*(u:ℂ)^(s-1))
  have him : Real.exp '' (Set.univ:Set ℝ)=Set.Ioi 0 := by
    simpa using Real.range_exp
  rw [him] at hi
  rw [hi]
  simp only [Measure.restrict_univ,abs_of_pos (Real.exp_pos _)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos y).ne')]
  rw [←Complex.ofReal_log (Real.exp_pos y).le,Real.log_exp]
  rw [Complex.real_smul,Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
  unfold logKernel
  congr 1
  push_cast
  ring
lemma gaussian_factor (h : ℝ) (hh : 0<h) :
    ((Real.pi:ℂ)/(1/(2*(h:ℂ)^2)))^(1/2:ℂ)=(Real.sqrt (2*Real.pi):ℂ)*(h:ℂ) := by
  have he : (Real.pi:ℂ)/(1/(2*(h:ℂ)^2))=((2*Real.pi*h^2:ℝ):ℂ) := by push_cast;field_simp <;> ring
  rw [he]
  have hx : (0:ℝ)≤2*Real.pi*h^2 := by positivity
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,←Complex.ofReal_cpow hx,←Real.sqrt_eq_rpow]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs,abs_of_pos hh,Complex.ofReal_mul]
lemma exponential_gaussian_fourier (h : ℝ) (hh : 0<h) (a x : ℝ) :
    𝓕 (fun t : ℝ => Complex.exp (-(t:ℂ)^2/(2*(h:ℂ)^2)+(a:ℂ)*t)) x=
      (Real.sqrt (2*Real.pi):ℂ)*(h:ℂ)*
        Complex.exp ((h:ℂ)^2/2*((a:ℂ)-2*(Real.pi:ℂ)*I*x)^2) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul,←Complex.exp_add]
  have he (t : ℝ) : ((-2*Real.pi*t*x:ℝ):ℂ)*I+
      (-(t:ℂ)^2/(2*(h:ℂ)^2)+(a:ℂ)*t)=
      (-1/(2*(h:ℂ)^2))*(t:ℂ)^2+((a:ℂ)-2*(Real.pi:ℂ)*I*x)*t+0 := by push_cast;ring
  simp_rw [he]
  have hb : (-1/(2*(h:ℂ)^2)).re<0 := by
    have he : (-1/(2*(h:ℂ)^2))=((-1/(2*h^2):ℝ):ℂ) := by push_cast;rfl
    rw [he,Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  rw [integral_cexp_quadratic hb]
  have hf : -( -1/(2*(h:ℂ)^2))=1/(2*(h:ℂ)^2) := by ring
  rw [hf,gaussian_factor h hh]
  congr 1
  congr 1
  field_simp
  ring
lemma log_kernel_exp_rewrite (s : ℂ) (y : ℝ) :
    (Real.exp y) • ((Real.exp (-Real.exp y):ℂ)*(Real.exp y:ℂ)^(s-1))=logKernel s y := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos y).ne')]
  rw [←Complex.ofReal_log (Real.exp_pos y).le,Real.log_exp]
  rw [Complex.real_smul,Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
  unfold logKernel
  congr 1
  push_cast
  ring
lemma log_kernel_integrable (s : ℂ) (hs : 0<s.re) : Integrable (logKernel s) := by
  have he : Real.exp '' (Set.univ:Set ℝ)=Set.Ioi 0 := by simpa using Real.range_exp
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (fun y (_ : y ∈ (Set.univ:Set ℝ)) => (Real.hasDerivAt_exp y).hasDerivWithinAt)
    (fun x _ y _ h => Real.exp_injective h)
    (fun u : ℝ => (Real.exp (-u):ℂ)*(u:ℂ)^(s-1))).mp
      (he.symm ▸ Complex.GammaIntegral_convergent hs)
  simpa only [IntegrableOn,Measure.restrict_univ,abs_of_pos (Real.exp_pos _),
    log_kernel_exp_rewrite] using hi
noncomputable def window (T h t : ℝ) : ℂ :=
  Complex.exp ((Real.pi*(t+T)/4-t^2/(2*h^2):ℝ):ℂ)
noncomputable def gammaWindow (T h t : ℝ) : ℂ :=
  Complex.Gamma (1/4+(((t+T)/2:ℝ):ℂ)*I)*window T h t
noncomputable def Q (T h x y : ℝ) : ℂ :=
  (Real.sqrt (2*Real.pi):ℂ)*(h:ℂ)*
    Complex.exp ((Real.pi*T/4:ℝ)+((h:ℂ)^2/2)*
      ((Real.pi/4:ℝ)+I*((y/2-2*Real.pi*x:ℝ):ℂ))^2+I*(T:ℂ)*y/2)
noncomputable def joint (T h x t y : ℝ) : ℂ :=
  logKernel (1/4+(((t+T)/2:ℝ):ℂ)*I) y*window T h t*
    Complex.exp (((-2*Real.pi*t*x:ℝ):ℂ)*I)
lemma window_integrable (T h : ℝ) (hh : 0<h) : Integrable (window T h) := by
  have hb : (-(1/(2*(h:ℂ)^2))).re<0 := by
    have he : (-(1/(2*(h:ℂ)^2)))=((-1/(2*h^2):ℝ):ℂ) := by push_cast;ring
    rw [he,ofReal_re]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have he (t : ℝ) : window T h t=Complex.exp (
    (-(1/(2*(h:ℂ)^2)))*(t:ℂ)^2+(Real.pi/4:ℝ)*t+(Real.pi*T/4:ℝ)) := by
    unfold window
    congr 1
    push_cast
    ring
  change Integrable (fun t : ℝ => window T h t)
  simp_rw [he]
  exact integrable_cexp_quadratic' hb _ _
lemma log_kernel_norm (s : ℂ) (y : ℝ) :
    ‖logKernel s y‖=Real.exp (-Real.exp y+s.re*y) := by
  rw [logKernel,Complex.norm_exp]
  congr 1
  simp only [add_re,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
lemma joint_norm (T h x t y : ℝ) :
    ‖joint T h x t y‖=‖window T h t‖*‖logKernel (1/4) y‖ := by
  unfold joint
  rw [norm_mul,norm_mul,Complex.norm_exp]
  have he : (((-2*Real.pi*t*x:ℝ):ℂ)*I).re=0 := by simp
  rw [he,Real.exp_zero,mul_one,log_kernel_norm,log_kernel_norm]
  have hr : (1/4+(((t+T)/2:ℝ):ℂ)*I:ℂ).re=(1/4:ℂ).re := by simp
  rw [hr]
  ring
lemma joint_integrable (T h x : ℝ) (hh : 0<h) :
    Integrable (fun p : ℝ×ℝ => joint T h x p.1 p.2) := by
  have hm := (window_integrable T h hh).norm.mul_prod
    (log_kernel_integrable (1/4) (by norm_num)).norm
  apply hm.mono'
  · have hc : Continuous (fun p : ℝ×ℝ => joint T h x p.1 p.2) := by
      unfold joint logKernel window
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [] with p
    exact (joint_norm T h x p.1 p.2).le
lemma inner_joint (T h x y : ℝ) (hh : 0<h) :
    (∫ t : ℝ, joint T h x t y)=
      Complex.exp ((-Real.exp y+y/4:ℝ):ℂ)*Q T h x y := by
  let b : ℂ := -1/(2*(h:ℂ)^2)
  let c : ℂ := (Real.pi/4:ℝ)+I*((y/2-2*Real.pi*x:ℝ):ℂ)
  let d : ℂ := (-Real.exp y+y/4+Real.pi*T/4:ℝ)+I*(T:ℂ)*y/2
  have hb : b.re<0 := by
    have he : b=((-1/(2*h^2):ℝ):ℂ) := by dsimp [b];push_cast;ring
    rw [he,Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have he (t : ℝ) : joint T h x t y=Complex.exp (b*(t:ℂ)^2+c*t+d) := by
    unfold joint logKernel window
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    dsimp [b,c,d]
    push_cast
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic hb]
  have hn : -b=1/(2*(h:ℂ)^2) := by dsimp [b];ring
  rw [hn,gaussian_factor h hh]
  have hr : d-c^2/(4*b)=((-Real.exp y+y/4:ℝ):ℂ)+
      ((Real.pi*T/4:ℝ)+((h:ℂ)^2/2)*c^2+I*(T:ℂ)*y/2) := by
    dsimp [b,d]
    push_cast
    field_simp
    ring
  rw [hr,Complex.exp_add]
  dsimp [Q,c]
  ring
lemma gamma_window_fourier (T h x : ℝ) (hh : 0<h) :
    𝓕 (gammaWindow T h) x=
      ∫ y : ℝ, Complex.exp ((-Real.exp y+y/4:ℝ):ℂ)*Q T h x y := by
  have hi (t : ℝ) : (∫ y : ℝ, joint T h x t y)=
      Complex.Gamma (1/4+(((t+T)/2:ℝ):ℂ)*I)*window T h t*
        Complex.exp (((-2*Real.pi*t*x:ℝ):ℂ)*I) := by
    simp only [joint,integral_mul_const]
    rw [←gamma_log_integral _ (by norm_num)]
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ t : ℝ, ∫ y : ℝ, joint T h x t y := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [hi]
      dsimp [gammaWindow]
      ring
    _ = ∫ y : ℝ, ∫ t : ℝ, joint T h x t y :=
      integral_integral_swap (joint_integrable T h x hh)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact inner_joint T h x y hh
end RHBatch01GammaFourier

end

section
set_option autoImplicit false
set_option maxHeartbeats 0
open Complex MeasureTheory Set
namespace RHBatch01GaussianTaylor
open RHBatch01GammaFourier RHBatch01Taylor
lemma gamma_window_norm (T h t : ℝ) : ‖gammaWindow T h t‖≤6*Real.exp (-t^2/(2*h^2)) := by
  have h := TaoFivePrimes.rh_high_height_scaled_gamma_bound.2 T t h 0
  simpa only [pow_zero,mul_one,one_mul,gammaWindow,window,Complex.ofReal_exp] using h
lemma pow_exp_factorial (v : ℝ) (hv : 0≤v) (n : Nat) :
    v^n*Real.exp (-v)≤(n.factorial:ℝ) := by
  have hp := Real.pow_div_factorial_le_exp v hv n
  rw [div_le_iff₀ (show (0:ℝ)<n.factorial by positivity)] at hp
  have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-v)).le
  have he : Real.exp v*(n.factorial:ℝ)*Real.exp (-v)=(n.factorial:ℝ) := by
    calc
      _ = n.factorial*(Real.exp v*Real.exp (-v)) := by ring
      _ = _ := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  simpa only [he] using hm
lemma young_gaussian (t : ℝ) :
    Real.exp (-t^2/800+|t|/128)≤3*Real.exp (-t^2/1600) := by
  have hy : -t^2/800+|t|/128≤1-t^2/1600 := by
    nlinarith [sq_abs t,sq_nonneg (|t|-25/4)]
  calc
    _ ≤ Real.exp (1-t^2/1600) := Real.exp_le_exp.mpr hy
    _ = Real.exp 1*Real.exp (-t^2/1600) := by rw [sub_eq_add_neg,Real.exp_add,neg_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
lemma polynomial_gaussian (t : ℝ) :
    |t|^20*Real.exp (-t^2/1600)≤
      (3200:ℝ)^10*((10).factorial:ℝ)*Real.exp (-t^2/3200) := by
  have hp := pow_exp_factorial (t^2/3200) (by positivity) 10
  have he : |t|^20=(3200:ℝ)^10*(t^2/3200)^10 := by
    rw [show (20:Nat)=2*10 by norm_num,pow_mul,sq_abs]
    ring
  have he' : -t^2/1600= -t^2/3200+(-t^2/3200) := by ring
  rw [he,he',Real.exp_add]
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (Real.exp_pos (-t^2/3200)).le)
    (show 0≤(3200:ℝ)^10 by positivity)
  convert hm using 1 <;> first | rfl | ring
noncomputable def remainder (T δ t : ℝ) : ℂ :=
  gammaWindow T 20 t*(Complex.exp (-2*(Real.pi:ℂ)*I*(δ:ℂ)*t)-
    ∑ k ∈ Finset.range 20, (-2*(Real.pi:ℂ)*I*(δ:ℂ)*t)^k/(k.factorial:ℂ))
noncomputable def constant : ℝ :=
  18*(1/128:ℝ)^20*(3200:ℝ)^10*((10).factorial:ℝ)/((20).factorial:ℝ)
lemma remainder_norm (T δ t : ℝ) (hδ : |δ|≤1/1024) :
    ‖remainder T δ t‖ ≤ constant*Real.exp (-t^2/3200) := by
  let z : ℂ := -2*(Real.pi:ℂ)*I*(δ:ℂ)*t
  have hn : ‖z‖≤|t|/128 := by
    dsimp [z]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,norm_neg,
      norm_ofNat,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_lt_four,Real.pi_pos,abs_nonneg δ,abs_nonneg t,
      mul_nonneg (abs_nonneg t) (sub_nonneg.mpr hδ),
      mul_nonneg (abs_nonneg δ) (sub_nonneg.mpr Real.pi_lt_four.le)]
  have hg := gamma_window_norm T 20 t
  norm_num at hg
  have hr := exp_factorial_remainder z 20
  have hz : ‖remainder T δ t‖=‖gammaWindow T 20 t‖*
      ‖Complex.exp z-∑ k ∈ Finset.range 20, z^k/(k.factorial:ℂ)‖ := by rw [remainder,norm_mul]
  rw [hz]
  calc
    _ ≤ (6*Real.exp (-t^2/800))*((|t|/128)^20/((20).factorial:ℝ)*Real.exp (|t|/128)) := by
      apply mul_le_mul hg _ (norm_nonneg _) (by positivity)
      apply hr.trans
      gcongr
    _ = (6*(1/128:ℝ)^20/((20).factorial:ℝ))*|t|^20*
        Real.exp (-t^2/800+|t|/128) := by rw [Real.exp_add];ring
    _ ≤ (18*(1/128:ℝ)^20/((20).factorial:ℝ))*(|t|^20*Real.exp (-t^2/1600)) := by
      have hm := mul_le_mul_of_nonneg_left (young_gaussian t)
        (show 0≤(6*(1/128:ℝ)^20/((20).factorial:ℝ))*|t|^20 by positivity)
      convert hm using 1 <;> first | rfl | ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left (polynomial_gaussian t)
        (show 0≤18*(1/128:ℝ)^20/((20).factorial:ℝ) by positivity)
      convert hm using 1 <;> first | rfl | (simp only [constant];ring)
end RHBatch01GaussianTaylor

end

section
set_option autoImplicit false
set_option maxHeartbeats 0
open Complex MeasureTheory Set
namespace RHBatch01GaussianTaylor
open RHBatch01GammaFourier
lemma gamma_window_continuous (T h : ℝ) : Continuous (gammaWindow T h) := by
  have hc : Continuous (fun t : ℝ => Complex.Gamma (1/4+(((t+T)/2:ℝ):ℂ)*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Complex.continuousAt_Gamma _ ?_).comp
    · fun_prop
    · intro m hm
      have hz : 0<(1/4+(((t+T)/2:ℝ):ℂ)*I).re := by simp
      rw [hm] at hz
      have hmr : (0:ℝ) ≤ m := by positivity
      simp only [neg_re,natCast_re] at hz
      linarith
  have hw : Continuous (window T h) := by unfold window;fun_prop
  exact hc.mul hw
lemma remainder_continuous (T δ : ℝ) : Continuous (remainder T δ) := by
  have hg := gamma_window_continuous T 20
  unfold remainder
  apply hg.mul
  fun_prop
lemma gaussian_bound_integrable : Integrable (fun t : ℝ => Real.exp (-t^2/3200)) := by
  convert integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/3200) using 1
  ext t
  congr 1
  ring
lemma remainder_integrable (T δ : ℝ) (hδ : |δ|≤1/1024) : Integrable (remainder T δ) := by
  apply (gaussian_bound_integrable.const_mul constant).mono' (remainder_continuous T δ).aestronglyMeasurable
  filter_upwards [] with t
  exact remainder_norm T δ t hδ
lemma gaussian_mass_le : (∫ t : ℝ, Real.exp (-t^2/3200))≤120 := by
  have he : (fun t : ℝ => Real.exp (-t^2/3200))=(fun t : ℝ => Real.exp (-(1/3200:ℝ)*t^2)) := by
    ext t
    congr 1
    ring
  rw [he,integral_gaussian]
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · norm_num
    nlinarith [Real.pi_lt_four]
lemma constant_mass_small : constant*120≤1/10^15 := by
  norm_num [constant,Nat.factorial]
lemma modulated_remainder_integral (T δ x : ℝ) (hδ : |δ|≤1/1024) :
    ‖∫ t : ℝ, remainder T δ t*Complex.exp (((-2*Real.pi*t*x:ℝ):ℂ)*I)‖≤1/10^15 := by
  have hc : 0≤constant := by unfold constant;positivity
  have hb : ∀ᵐ t : ℝ ∂volume,
      ‖remainder T δ t*Complex.exp (((-2*Real.pi*t*x:ℝ):ℂ)*I)‖≤constant*Real.exp (-t^2/3200) := by
    filter_upwards [] with t
    rw [norm_mul,Complex.norm_exp]
    have he : (((-2*Real.pi*t*x:ℝ):ℂ)*I).re=0 := by simp
    rw [he,Real.exp_zero,mul_one]
    exact remainder_norm T δ t hδ
  calc
    _ ≤ ∫ t : ℝ, constant*Real.exp (-t^2/3200) :=
      norm_integral_le_of_norm_le (gaussian_bound_integrable.const_mul constant) hb
    _ = constant*(∫ t : ℝ, Real.exp (-t^2/3200)) := integral_const_mul _ _
    _ ≤ constant*120 := mul_le_mul_of_nonneg_left gaussian_mass_le hc
    _ ≤ _ := constant_mass_small
end RHBatch01GaussianTaylor

end

section
set_option autoImplicit false
set_option maxHeartbeats 0
open Complex MeasureTheory Set
open scoped FourierTransform Topology
namespace RHBatch01GammaTaylorFourier
open RHBatch01GammaFourier RHBatch01GaussianTaylor
noncomputable def phase (x t : ℝ) : ℂ := Complex.exp (((-2*Real.pi*t*x:ℝ):ℂ)*I)
lemma phase_norm (x t : ℝ) : ‖phase x t‖=1 := by simp [phase,Complex.norm_exp]
lemma modulate_integrable (f : ℝ→ℂ) (hf : Integrable f) (x : ℝ) :
    Integrable (fun t : ℝ => f t*phase x t) := by
  apply hf.norm.mono'
  · have hc : Continuous (phase x) := by unfold phase;fun_prop
    exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · filter_upwards [] with t
    rw [norm_mul,phase_norm,mul_one]
lemma fourier_eq (f : ℝ→ℂ) (x : ℝ) : 𝓕 f x=∫ t : ℝ, f t*phase x t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul,phase,mul_comm]
noncomputable def moment (T : ℝ) (k : Nat) (t : ℝ) : ℂ :=
  gammaWindow T 20 t*(-2*(Real.pi:ℂ)*I*(t:ℂ))^k
lemma moment_integrable (T : ℝ) (k : Nat) : Integrable (moment T k) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (b:=(1/800:ℝ)) (by norm_num)
    (s:=(k:ℝ)) (by
      have hk : (0:ℝ)≤k := by positivity
      linarith)
  have hi' : Integrable (fun t : ℝ => |t|^k*Real.exp (-t^2/800)) := by
    convert hi.norm using 1
    ext t
    rw [Real.norm_eq_abs,abs_mul,Real.rpow_natCast,abs_pow,abs_of_pos (Real.exp_pos _)]
    congr 2
    ring
  have hc : Continuous (moment T k) := by
    have hg := gamma_window_continuous T 20
    unfold moment
    fun_prop
  apply (hi'.const_mul (6*(2*Real.pi)^k)).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  have hg := TaoFivePrimes.rh_high_height_scaled_gamma_bound.2 T t 20 k
  norm_num only [show (2*(20:ℝ)^2)=800 by norm_num] at hg
  simpa only [moment,gammaWindow,window,show (2*(20:ℝ)^2)=800 by norm_num,
    Complex.ofReal_exp,mul_pow,mul_assoc] using hg
noncomputable def polynomial (T δ t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range 20, ((δ:ℂ)^k/(k.factorial:ℂ))*moment T k t
lemma polynomial_integrable (T δ : ℝ) : Integrable (polynomial T δ) := by
  exact integrable_finsetSum _ (fun k hk => (moment_integrable T k).const_mul _)
lemma remainder_eq (T δ t : ℝ) :
    remainder T δ t=gammaWindow T 20 t*phase δ t-polynomial T δ t := by
  unfold remainder phase polynomial moment
  rw [mul_sub,Finset.mul_sum]
  congr 1
  · congr 2
    push_cast
    ring
  · apply Finset.sum_congr rfl
    intro k hk
    have he : -2*(Real.pi:ℂ)*I*(δ:ℂ)*t=(δ:ℂ)*(-2*(Real.pi:ℂ)*I*(t:ℂ)) := by ring
    rw [he,mul_pow]
    ring
lemma shifted_fourier (T δ x : ℝ) :
    𝓕 (gammaWindow T 20) (x+δ)=𝓕 (fun t : ℝ => gammaWindow T 20 t*phase δ t) x := by
  rw [fourier_eq,fourier_eq]
  apply integral_congr_ae
  filter_upwards [] with t
  unfold phase
  conv_rhs => rw [mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring
lemma polynomial_fourier (T δ x : ℝ) :
    𝓕 (polynomial T δ) x=
      ∑ k ∈ Finset.range 20, ((δ:ℂ)^k/(k.factorial:ℂ))*𝓕 (moment T k) x := by
  rw [fourier_eq]
  simp only [polynomial,Finset.sum_mul]
  simp only [mul_assoc]
  rw [integral_finsetSum _ (fun k hk =>
    (modulate_integrable (moment T k) (moment_integrable T k) x).const_mul _)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [fourier_eq,←integral_const_mul]
lemma fourier_taylor_error (T δ x : ℝ) (hδ : |δ|≤1/1024) :
    ‖𝓕 (gammaWindow T 20) (x+δ)-
      ∑ k ∈ Finset.range 20, ((δ:ℂ)^k/(k.factorial:ℂ))*𝓕 (moment T k) x‖≤1/10^15 := by
  have hg : Integrable (gammaWindow T 20) := by
    convert moment_integrable T 0 using 1
    ext t
    simp [moment]
  rw [shifted_fourier,←polynomial_fourier,fourier_eq,fourier_eq]
  rw [←integral_sub (modulate_integrable _ (modulate_integrable _ hg δ) x)
    (modulate_integrable _ (polynomial_integrable T δ) x)]
  have he : (fun t : ℝ => (gammaWindow T 20 t*phase δ t)*phase x t-polynomial T δ t*phase x t)=
      (fun t : ℝ => remainder T δ t*phase x t) := by
    ext t
    rw [remainder_eq]
    ring
  rw [he]
  exact modulated_remainder_integral T δ x hδ
end RHBatch01GammaTaylorFourier

end

section
set_option autoImplicit false
set_option maxHeartbeats 0
open Complex MeasureTheory Set
open scoped FourierTransform Topology
namespace RHBatch01GammaTimeTail
open RHBatch01GammaFourier RHBatch01GammaTaylorFourier
noncomputable def scaledMoment (T : ℝ) (k : Nat) (t : ℝ) : ℂ :=
  moment T k t/((k.factorial:ℂ)*(512:ℂ)^k)
lemma scaled_moment_norm (T t : ℝ) (k : Nat) :
    ‖scaledMoment T k t‖≤6*Real.exp (|t|/64-t^2/800) := by
  have hd : (0:ℝ)<(k.factorial:ℝ)*(512:ℝ)^k := by positivity
  have hg := TaoFivePrimes.rh_high_height_scaled_gamma_bound.2 T t 20 k
  norm_num only [show (2*(20:ℝ)^2)=800 by norm_num] at hg
  have hbase : ‖moment T k t‖≤6*(2*Real.pi*|t|)^k*Real.exp (-t^2/800) := by
    simpa only [moment,gammaWindow,window,Complex.ofReal_exp,
      show (2*(20:ℝ)^2)=800 by norm_num] using hg
  rw [scaledMoment,norm_div,norm_mul,norm_natCast,norm_pow,norm_ofNat]
  apply (div_le_div_of_nonneg_right hbase hd.le).trans
  have he : (6*(2*Real.pi*|t|)^k*Real.exp (-t^2/800))/((k.factorial:ℝ)*512^k)=
      6*((Real.pi*|t|/256)^k/(k.factorial:ℝ))*Real.exp (-t^2/800) := by
    rw [div_pow]
    field_simp
    rw [show (512:ℝ)^k=(2:ℝ)^k*256^k by rw [←mul_pow];norm_num]
    ring
  rw [he]
  have hp := Real.pow_div_factorial_le_exp (Real.pi*|t|/256) (by positivity) k
  have hu : Real.pi*|t|/256≤|t|/64 := by nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr Real.pi_lt_four.le)]
  calc
    _ ≤ 6*Real.exp (Real.pi*|t|/256)*Real.exp (-t^2/800) := by gcongr
    _ ≤ 6*Real.exp (|t|/64)*Real.exp (-t^2/800) := by gcongr
    _ = _ := by rw [mul_assoc,←Real.exp_add];congr 2;ring
lemma scaled_moment_tail (T t : ℝ) (k : Nat) (ht : 256≤|t|) :
    ‖scaledMoment T k t‖≤6*Real.exp (-|t|/4) := by
  apply (scaled_moment_norm T t k).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_abs t,mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht)]
lemma positive_alias_term (T t : ℝ) (k n : Nat) (ht : -256≤t) :
    ‖scaledMoment T k (t+(n+1:ℝ)*512)‖≤6*Real.exp (-64*(n+1:ℝ)) := by
  have hn : (0:ℝ)≤n := by positivity
  have ha : 256≤t+(n+1:ℝ)*512 := by linarith
  have habs : |t+(n+1:ℝ)*512|=t+(n+1:ℝ)*512 := abs_of_nonneg (by linarith)
  apply (scaled_moment_tail T _ k (by rw [habs];exact ha)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [habs]
  linarith
lemma negative_alias_term (T t : ℝ) (k n : Nat) (ht : t≤256) :
    ‖scaledMoment T k (t-(n+1:ℝ)*512)‖≤6*Real.exp (-64*(n+1:ℝ)) := by
  have hn : (0:ℝ)≤n := by positivity
  have ha : t-(n+1:ℝ)*512≤ -256 := by linarith
  have habs : |t-(n+1:ℝ)*512|= -(t-(n+1:ℝ)*512) := abs_of_nonpos (by linarith)
  apply (scaled_moment_tail T _ k (by rw [habs];linarith)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [habs]
  linarith
end RHBatch01GammaTimeTail

end

section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01MomentFactor
noncomputable def factor (t : ℝ) (k : Nat) : ℂ :=
  (-2*(Real.pi:ℂ)*I*(t:ℂ))^k/((k.factorial:ℂ)*(512:ℂ)^k)
lemma factor_bound (t : ℝ) (k : Nat) (ht : |t|≤256) : ‖factor t k‖≤81 := by
  have hp : 0≤Real.pi*|t|/256 := by positivity
  have hu : Real.pi*|t|/256≤4 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  have hh : ‖factor t k‖=(Real.pi*|t|/256)^k/(k.factorial:ℝ) := by
    unfold factor
    simp only [norm_div,norm_pow,norm_mul,norm_natCast,norm_ofNat]
    simp only [norm_mul,norm_neg,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Complex.norm_I,mul_one]
    rw [div_pow]
    field_simp
    rw [show (512:ℝ)^k=(2:ℝ)^k*256^k by rw [←mul_pow];norm_num]
    ring
  rw [hh]
  calc
    _ ≤ Real.exp (Real.pi*|t|/256) := Real.pow_div_factorial_le_exp _ hp k
    _ ≤ Real.exp 4 := Real.exp_le_exp.mpr hu
    _ = (Real.exp 1)^4 := by simpa using (Real.exp_nat_mul (1:ℝ) (4:Nat)).symm
    _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
    _ = 81 := by norm_num
end RHBatch01MomentFactor

end

section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01PowerPerturbation
lemma power_error (a b : ℂ) (M ε : ℝ) (hM : 1≤M) (hε : 0≤ε)
    (ha : ‖a‖≤M) (hb : ‖b‖≤M) (he : ‖a-b‖≤ε) (n : Nat) :
    ‖a^n-b^n‖≤(2*M)^n*ε := by
  induction n with
  | zero => simpa using hε
  | succ n ih =>
    have hmn : M^n≤(2*M)^n := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hs : M^n≤M*(2*M)^n :=
      hmn.trans (le_mul_of_one_le_left (by positivity) hM)
    calc
      _ = ‖(a-b)*a^n+b*(a^n-b^n)‖ := by congr 1;ring
      _ ≤ ‖(a-b)*a^n‖+‖b*(a^n-b^n)‖ := norm_add_le _ _
      _ ≤ ε*M^n+M*((2*M)^n*ε) := by
        rw [norm_mul,norm_mul,norm_pow]
        exact add_le_add (mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) ha _)
          (by positivity) hε) (mul_le_mul hb ih (norm_nonneg _) (by linarith))
      _ ≤ ε*(M*(2*M)^n)+M*((2*M)^n*ε) := by gcongr
      _ = _ := by rw [pow_succ];ring
end RHBatch01PowerPerturbation

end

section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01MomentPi
open RHBatch01MomentFactor
noncomputable def base (t p : ℝ) : ℂ := I*((-p*t/256:ℝ):ℂ)
noncomputable def seedFactor (t p : ℝ) (k : Nat) : ℂ := (base t p)^k/(k.factorial:ℂ)
lemma base_norm (t p : ℝ) (ht : |t|≤256) (hp : 0≤p ∧ p≤4) : ‖base t p‖≤4 := by
  rw [base,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_mul,abs_neg,abs_of_nonneg hp.1]
  norm_num
  nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr ht)]
lemma base_error (t p : ℝ) (ht : |t|≤256) (hp : |Real.pi-p|≤1/10^50) :
    ‖base t Real.pi-base t p‖≤1/10^50 := by
  have he : base t Real.pi-base t p=I*((-(Real.pi-p)*t/256:ℝ):ℂ) := by
    unfold base;push_cast;ring
  rw [he,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_mul,abs_neg]
  norm_num
  nlinarith [mul_nonneg (abs_nonneg (Real.pi-p)) (sub_nonneg.mpr ht)]
lemma factor_eq (t : ℝ) (k : Nat) : factor t k=seedFactor t Real.pi k := by
  unfold factor seedFactor
  have he : -2*(Real.pi:ℂ)*I*(t:ℂ)=512*base t Real.pi := by
    unfold base
    push_cast
    ring
  rw [he,mul_pow]
  have hf : (k.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hf]
lemma factor_error (t p : ℝ) (k : Nat) (ht : |t|≤256) (hk : k≤25)
    (hp : 0≤p ∧ p≤4) (he : |Real.pi-p|≤1/10^50) :
    ‖factor t k-seedFactor t p k‖≤1/10^27 := by
  have h := RHBatch01PowerPerturbation.power_error (base t Real.pi) (base t p) 4 (1/10^50)
    (by norm_num) (by positivity)
    (base_norm t Real.pi ht ⟨Real.pi_pos.le,Real.pi_lt_four.le⟩)
    (base_norm t p ht hp) (base_error t p ht he) k
  rw [factor_eq,seedFactor,seedFactor,←sub_div,norm_div,Complex.norm_natCast]
  calc
    _ ≤ ‖(base t Real.pi)^k-(base t p)^k‖ :=
      div_le_self (norm_nonneg _) (by exact_mod_cast (show 1≤k.factorial from Nat.factorial_pos k))
    _ ≤ (2*4:ℝ)^k*(1/10^50) := h
    _ ≤ (8:ℝ)^25*(1/10^50) := by
      have hm := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤8) hk) (by positivity : (0:ℝ)≤1/10^50)
      norm_num at hm ⊢
      exact hm
    _ ≤ _ := by norm_num
end RHBatch01MomentPi

end

section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Complex
namespace RHBatch01MomentPi
lemma seeded_moment_error (gamma proposal rounded : ℂ) (t p : ℝ) (k : Nat)
    (ht : |t|≤256) (hk : k≤25) (hp : 0≤p ∧ p≤4)
    (hpi : |Real.pi-p|≤1/10^50) (hn : ‖gamma‖≤6)
    (he : ‖gamma-proposal‖≤1/10^25)
    (hr : ‖proposal*seedFactor t p k-rounded‖≤2/(2:ℝ)^80) :
    ‖gamma*RHBatch01MomentFactor.factor t k-rounded‖≤1/10^23 := by
  have hpN : ‖proposal‖≤7 := by
    have h := norm_sub_le_norm_sub_add_norm_sub proposal gamma 0
    simp only [sub_zero,norm_sub_rev proposal gamma] at h
    linarith
  have h1 : ‖gamma*RHBatch01MomentFactor.factor t k-proposal*RHBatch01MomentFactor.factor t k‖≤81/10^25 := by
    rw [←sub_mul,norm_mul]
    exact (mul_le_mul he (RHBatch01MomentFactor.factor_bound t k ht) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : ‖proposal*RHBatch01MomentFactor.factor t k-proposal*seedFactor t p k‖≤7/10^27 := by
    rw [←mul_sub,norm_mul]
    exact (mul_le_mul hpN (factor_error t p k ht hk hp hpi) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h2 hr)))).trans (by norm_num)
end RHBatch01MomentPi

end

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Complex
namespace RHBatch01MomentArithmetic
open RHBatch01GammaArithmetic RHBatch01LogData
noncomputable def value (z : Int×Int) : ℂ := (z.1:ℂ)+(z.2:ℂ)*I
noncomputable def raw (v : Record) : ℂ := value (rawPair v)/(D:ℂ)^9
noncomputable def rounded (i : Nat) (v : Record) (k : Nat) : ℂ := value (moment i v k)/(2:ℂ)^80
lemma rotate_value (z : Int×Int) (k : Nat) : value (rotate z k)=I^k*value z := by
  rw [Complex.I_pow_eq_pow_mod]
  have hk : k%4<4 := Nat.mod_lt _ (by decide)
  generalize h : k%4=j at hk ⊢
  interval_cases j <;> simp [rotate,h,value,Complex.I_sq,Complex.I_pow_three] <;> ring_nf <;> simp [Complex.I_sq]
lemma denominator_pos (k : Nat) : 0 < denominator k := by
  unfold denominator D
  positivity
lemma unrounded_moment (i : Nat) (v : Record) (k : Nat) :
    raw v*RHBatch01MomentPi.seedFactor (((((i:Int)-8192: Int):ℝ)/32)) ((P:ℝ)/10^50) k =
      value (rotate (rawPair v) k)*((-(P:Int)*((i:Int)-8192):Int):ℂ)^k/(denominator k:ℂ) := by
  have he : RHBatch01MomentPi.base (((((i:Int)-8192: Int):ℝ)/32)) ((P:ℝ)/10^50) =
      I*((-(P:Int)*((i:Int)-8192):Int):ℂ)/(8192*10^50:ℂ) := by
    unfold RHBatch01MomentPi.base
    push_cast
    ring
  rw [rotate_value]
  unfold raw RHBatch01MomentPi.seedFactor
  rw [he,div_pow,mul_pow]
  simp only [denominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

lemma rounding (i : Nat) (v : Record) (k : Nat) :
    ‖raw v*RHBatch01MomentPi.seedFactor (((((i:Int)-8192: Int):ℝ)/32)) ((P:ℝ)/10^50) k-
      rounded i v k‖≤2/(2:ℝ)^80 := by
  have h := RHBatch01DyadicRounding.int_complex_rounding_error
    ((rotate (rawPair v) k).1*(-(P:Int)*((i:Int)-8192))^k)
    ((rotate (rawPair v) k).2*(-(P:Int)*((i:Int)-8192))^k)
    (denominator k) (2^80) (denominator_pos k) (by positivity)
  rw [unrounded_moment]
  convert h using 1 <;> simp only [rounded,moment,value,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  ring
end RHBatch01MomentArithmetic

end

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Complex
namespace RHBatch01MomentArithmetic
open RHBatch01GammaArithmetic RHBatch01LogData
lemma raw_gamma (v : Record) :
    raw v = ((v.amplitude:ℂ)/(D:ℂ))*
      (if v.negative then starRingEnd ℂ (((v.cos:ℂ)+(v.sin:ℂ)*I)/(D:ℂ))
       else (((v.cos:ℂ)+(v.sin:ℂ)*I)/(D:ℂ)))^8 := by
  let w := RHBatch01GammaArithmetic.square (RHBatch01GammaArithmetic.square
    (RHBatch01GammaArithmetic.square ((v.cos:Int),(v.sin:Int))))
  have hw : value w=((v.cos:ℂ)+(v.sin:ℂ)*I)^8 :=
    RHBatch01GaussianIntegerPower.pow8_value v.cos v.sin
  have hd : (D:ℂ)≠0 := by norm_num [D]
  have hc := congrArg (starRingEnd ℂ) hw
  simp only [map_pow,map_add,map_mul,Complex.conj_natCast,Complex.conj_I] at hc
  cases hb : v.negative
  · simp only [hb,Bool.false_eq_true,↓reduceIte,raw,rawPair]
    calc
      _ = (v.amplitude:ℂ)*value w/(D:ℂ)^9 := by
        simp only [value,Int.cast_mul,Int.cast_natCast]
        ring
      _ = _ := by
        rw [hw,div_pow]
        field_simp [hd]
  · simp only [hb,↓reduceIte,raw,rawPair]
    have hn : value ((v.amplitude:Int)*w.1,(v.amplitude:Int)*(-w.2)) =
        (v.amplitude:ℂ)*((w.1:ℂ)-(w.2:ℂ)*I) := by
      simp only [value,Int.cast_mul,Int.cast_natCast,Int.cast_neg]
      ring
    change value ((v.amplitude:Int)*w.1,(v.amplitude:Int)*(-w.2))/(D:ℂ)^9=_
    rw [hn]
    have hc' : (w.1:ℂ)-(w.2:ℂ)*I=((v.cos:ℂ)-(v.sin:ℂ)*I)^8 := by
      simpa only [value,map_add,map_mul,map_intCast,Complex.conj_I,mul_neg,sub_eq_add_neg] using hc
    rw [hc']
    simp only [map_div₀,map_add,map_mul,Complex.conj_natCast,Complex.conj_I,mul_neg,sub_eq_add_neg,div_pow]
    field_simp [hd]
end RHBatch01MomentArithmetic

end

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Complex
namespace RHBatch01NormalizedMoment
open RHBatch01GammaArithmetic RHBatch01LogData RHBatch01MomentArithmetic
open RHBatch01GammaTimeTail RHBatch01GammaTaylorFourier RHBatch01GammaFourier
lemma physical (i : Nat) (hi : i<16384) :
    (sampleNumerator i:ℝ)/32=3289999808+(sampleIndex i:ℝ)/32 := by
  have hn : (0:Int)≤3289999808*32+sampleIndex i := by unfold sampleIndex;omega
  have he : ((sampleNumerator i:Int):ℝ)=(3289999808*32+sampleIndex i: Int) := by
    have h := Int.toNat_of_nonneg hn
    simpa only [sampleNumerator,Int.cast_natCast] using congrArg (fun n : Int => (n:ℝ)) h
  push_cast at he
  norm_cast at he
  push_cast
  linarith
lemma gamma_eq (i : Nat) (hi : i<16384) :
    gammaWindow 3289999808 20 ((sampleIndex i:ℝ)/32)=
      Complex.Gamma (1/4+((sampleNumerator i:ℂ)/64)*I)*
        Complex.exp (((Real.pi*((sampleNumerator i:ℝ)/64)/2-
          ((sampleIndex i:ℝ)/32)^2/800:ℝ):ℂ)) := by
  have he := physical i hi
  have hb : (sampleNumerator i:ℝ)/64=(((sampleIndex i:ℝ)/32)+3289999808)/2 := by linarith
  have hbc : (sampleNumerator i:ℂ)/64=
      (((((sampleIndex i:ℝ)/32)+3289999808)/2:ℝ):ℂ) := by
    have hh := congrArg Complex.ofReal hb
    push_cast at hh ⊢
    exact hh
  have hex : Real.pi*((sampleNumerator i:ℝ)/64)/2-((sampleIndex i:ℝ)/32)^2/800=
      Real.pi*((sampleIndex i:ℝ)/32+3289999808)/4-((sampleIndex i:ℝ)/32)^2/(2*(20:ℝ)^2) := by
    rw [hb]
    ring
  unfold gammaWindow window
  rw [hbc,hex]

lemma scaled_eq (T t : ℝ) (k : Nat) :
    scaledMoment T k t=gammaWindow T 20 t*RHBatch01MomentFactor.factor t k := by
  unfold scaledMoment RHBatch01GammaTaylorFourier.moment RHBatch01MomentFactor.factor
  ring
lemma enclosure (i k : Nat) (hi : i<16384)
    (hg : RHBatch01GammaGuards.guard (RHBatch01GammaArithmetic.compute i)=true) (hk : k<26) :
    ‖scaledMoment 3289999808 k ((sampleIndex i:ℝ)/32)-
      rounded i (compute i) k‖≤1/10^23 := by
  have ht : |(sampleIndex i:ℝ)/32|≤256 := by
    unfold sampleIndex
    rw [abs_le]
    push_cast
    constructor <;> linarith [show (i:ℝ)<16384 by exact_mod_cast hi,Nat.cast_nonneg (α:=ℝ) i]
  have he := RHBatch01GammaAllSamples.enclosure i hi hg
  have hraw : RHBatch01GammaAllSamples.raw i=raw (compute i) := by
    rw [raw_gamma]
    unfold RHBatch01GammaAllSamples.raw RHBatch01ExpEnclosure.approximation RHBatch01SignedPhase.sign
    rw [RHBatch01GammaArithmetic.cos_eq,RHBatch01GammaArithmetic.sin_eq]
  rw [hraw,←gamma_eq i hi] at he
  have hn : ‖gammaWindow 3289999808 20 ((sampleIndex i:ℝ)/32)‖≤6 := by
    apply (RHBatch01GaussianTaylor.gamma_window_norm _ _ _).trans
    have hh : Real.exp (-((sampleIndex i:ℝ)/32)^2/(2*(20:ℝ)^2))≤1 :=
      Real.exp_le_one_iff.mpr (by
        apply div_nonpos_of_nonpos_of_nonneg
        · nlinarith [sq_nonneg ((sampleIndex i:ℝ)/32)]
        · norm_num)
    nlinarith
  have hpi : |Real.pi-(P:ℝ)/10^50|≤1/10^50 := by
    have hp := RHBatch01PiSeed.seed50
    have he : (P:ℝ)=(RHBatch01PiSeed.numerator50:ℝ) := by norm_num [P,RHBatch01PiSeed.numerator50]
    rw [he]
    rw [abs_of_nonneg (by linarith [hp.1])]
    push_cast at hp
    linarith [hp.2]
  rw [scaled_eq]
  exact RHBatch01MomentPi.seeded_moment_error _ _ _ _ _ k ht (by omega)
    (by norm_num [P]) hpi hn he (rounding i (compute i) k)
end RHBatch01NormalizedMoment

end

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RHBatch01DirichletBinaryLog
open RHBatch01LogData
lemma integer_log_error (n e : Nat) (he:e≤15) (hn:2^e≤n ∧ n≤2^(e+1)) :
    |Real.log (n:ℝ)-((e*log2+rounded (n-2^e) (n+2^e) D:Nat):ℝ)/D|≤
      16*(1/(D:ℝ)+1/10^38) := by
  have hp0:0<2^e := by positivity
  have hn0:0<n := lt_of_lt_of_le hp0 hn.1
  have hn':n≤2*2^e := by simpa only [pow_succ,Nat.mul_comm] using hn.2
  have hq:0<n+2^e := by omega
  have hp:3*(n-2^e)≤n+2^e := by omega
  have h:=log_rounded_error (n-2^e) (n+2^e) D hq (by decide) hp
  have hden:(2:ℝ)^e≠0 := by positivity
  have hnr:(n:ℝ)≠0 := by exact_mod_cast hn0.ne'
  have heq:(((n+2^e:Nat):ℝ)+(n-2^e:Nat))/
      (((n+2^e:Nat):ℝ)-(n-2^e:Nat))=(n:ℝ)/(2:ℝ)^e := by
    rw [Nat.cast_sub hn.1]
    push_cast
    field_simp
    ring
  rw [heq] at h
  have hlog:Real.log (n:ℝ)=(e:ℝ)*Real.log 2+Real.log ((n:ℝ)/(2:ℝ)^e) := by
    rw [Real.log_div hnr hden,Real.log_pow]
    ring
  have herr:Real.log (n:ℝ)-((e*log2+rounded (n-2^e) (n+2^e) D:Nat):ℝ)/D=
      (e:ℝ)*(Real.log 2-(log2:ℝ)/D)+
      (Real.log ((n:ℝ)/(2:ℝ)^e)-(rounded (n-2^e) (n+2^e) D:ℝ)/D) := by
    rw [hlog]
    push_cast
    ring
  rw [herr]
  have her:(e:ℝ)≤15 := by exact_mod_cast he
  have hmul:|(e:ℝ)*(Real.log 2-(log2:ℝ)/D)|≤15*(1/(D:ℝ)+1/10^38) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg e)]
    exact mul_le_mul her log2_error (abs_nonneg _) (by norm_num)
  exact ((abs_add_le _ _).trans (add_le_add hmul h)).trans_eq (by ring)
end RHBatch01DirichletBinaryLog
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RHBatch01DirichletLoga
open RHBatch01LogData RHBatch01DirichletArithmetic
noncomputable def trueLog (n : Nat) : ℝ := Real.log (n:ℝ)+Real.log Real.pi/2
lemma physical (n : Nat) (hn:0<n) : Real.log ((n:ℝ)*Real.sqrt Real.pi)=trueLog n := by
  unfold trueLog
  rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt Real.pi_pos.le]
lemma logpi_error : |Real.log Real.pi-((RHBatch01LogData.log2pi-RHBatch01LogData.log2:Nat):ℝ)/D|≤
    4*(1/(D:ℝ)+1/10^38)+1/10^50 := by
  have hn:RHBatch01LogData.log2≤RHBatch01LogData.log2pi := by decide +kernel
  have he:Real.log Real.pi-((RHBatch01LogData.log2pi-RHBatch01LogData.log2:Nat):ℝ)/D=
      (Real.log (2*Real.pi)-(RHBatch01LogData.log2pi:ℝ)/D)-(Real.log 2-(RHBatch01LogData.log2:ℝ)/D) := by
    rw [Nat.cast_sub hn,Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_pos.ne']
    ring
  rw [he]
  exact ((abs_sub _ _).trans (add_le_add RHBatch01LogData.log2pi_error RHBatch01LogData.log2_error)).trans_eq (by ring)
lemma loga_error (n : Nat) (he:exponent n≤15)
    (hn:2^(exponent n)≤n ∧ n≤2^(exponent n+1)) :
    |trueLog n-(loga n:ℝ)/D|≤1/10^36 := by
  have hl:=RHBatch01DirichletBinaryLog.integer_log_error n (exponent n) he hn
  change |Real.log (n:ℝ)-(logInput n:ℝ)/D|≤16*(1/(D:ℝ)+1/10^38) at hl
  let u:Nat:=RHBatch01LogData.log2pi-RHBatch01LogData.log2
  have hr:=RHBatch01DyadicRounding.nat_division_error u 2 (by decide)
  have hD:(0:ℝ)<D := by norm_num [D]
  have hround:|(u:ℝ)/(2*D)-((u/2:Nat):ℝ)/D|≤1/(D:ℝ) := by
    rw [show (u:ℝ)/(2*D)-((u/2:Nat):ℝ)/D=((u:ℝ)/2-((u/2:Nat):ℝ))/D by ring,
      abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right hr hD.le
  have hhalf:|Real.log Real.pi/2-(u:ℝ)/(2*D)|≤
      (4*(1/(D:ℝ)+1/10^38)+1/10^50)/2 := by
    rw [show Real.log Real.pi/2-(u:ℝ)/(2*D)=(Real.log Real.pi-(u:ℝ)/D)/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right logpi_error (by norm_num)
  have hsum:Real.log Real.pi/2-((u/2:Nat):ℝ)/D=
    (Real.log Real.pi/2-(u:ℝ)/(2*D))+((u:ℝ)/(2*D)-((u/2:Nat):ℝ)/D) := by ring
  have hc:|Real.log Real.pi/2-((u/2:Nat):ℝ)/D|≤
    (4*(1/(D:ℝ)+1/10^38)+1/10^50)/2+1/(D:ℝ) := by
    rw [hsum]
    exact (abs_add_le _ _).trans (add_le_add hhalf hround)
  have heq:trueLog n-(loga n:ℝ)/D=
    (Real.log (n:ℝ)-(logInput n:ℝ)/D)+(Real.log Real.pi/2-((u/2:Nat):ℝ)/D) := by
    unfold trueLog loga
    push_cast
    dsimp only [u]
    ring
  rw [heq]
  exact ((abs_add_le _ _).trans (add_le_add hl hc)).trans (by norm_num [D])
end RHBatch01DirichletLoga
end

end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Complex
namespace RHBatch01DirichletExponent
open RHBatch01DirichletArithmetic RHBatch01DirichletLoga RHBatch01LogData
lemma real_error (n : Nat) (he:exponent n≤15)
    (hn:2^(exponent n)≤n ∧ n≤2^(exponent n+1)) :
    |((compute n).realPart:ℝ)/D-(-trueLog n/2)|≤1/10^36 := by
  have h:=RHBatch01DyadicRounding.int_division_error (-(loga n:Int)) 2 (by decide)
  have hD:(0:ℝ)<D := by norm_num [D]
  have hr:|((compute n).realPart:ℝ)/D-(-(loga n:ℝ)/(2*D))|≤1/(D:ℝ) := by
    have hq:((compute n).realPart:ℝ)/D-(-(loga n:ℝ)/(2*D))=
      -((-(loga n:ℝ)/2-(((-(loga n:Int))/2:Int):ℝ))/D) := by
      change (((-(loga n:Int))/2:Int):ℝ)/D-(-(loga n:ℝ)/(2*D))=_
      push_cast
      ring
    rw [hq,abs_neg,abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right (by simpa only [Int.cast_neg,Int.cast_natCast,Nat.cast_ofNat] using h) hD.le
  have hl:|(-(loga n:ℝ)/(2*D))-(-trueLog n/2)|≤(1/10^36:ℝ)/2 := by
    rw [show -(loga n:ℝ)/(2*D)-(-trueLog n/2)=(trueLog n-(loga n:ℝ)/D)/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (loga_error n he hn) (by norm_num)
  exact ((abs_sub_le _ _ _).trans (add_le_add hr hl)).trans (by norm_num [D])
lemma phase_error (n : Nat) (he:exponent n≤15)
    (hn:2^(exponent n)≤n ∧ n≤2^(exponent n+1)) :
    |((compute n).phase:ℝ)/D-(-3289999808*trueLog n)|≤4/10^27 := by
  have h:=loga_error n he hn
  have heq:((compute n).phase:ℝ)/D-(-3289999808*trueLog n)=
    3289999808*(trueLog n-(loga n:ℝ)/D) := by
    change ((-3289999808*(loga n:Int):Int):ℝ)/D-(-3289999808*trueLog n)=_
    push_cast
    ring
  rw [heq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3289999808)]
  nlinarith
lemma true_nonnegative (n : Nat) (he:2^(exponent n)≤n) : 0≤trueLog n := by
  have hn:1≤n := (Nat.one_le_pow _ _ (by decide)).trans he
  have hn':(1:ℝ)≤n := by exact_mod_cast hn
  unfold trueLog
  have h1:=Real.log_nonneg hn'
  have h2:=Real.log_nonneg (by linarith [Real.pi_gt_three] : (1:ℝ)≤Real.pi)
  linarith
lemma true_weight_eq (n : Nat) :
    Complex.exp (-(1/2+I*(3289999808:ℂ))*(trueLog n:ℂ))=
      Complex.exp ((-trueLog n/2:ℝ):ℂ)*Complex.exp (I*((-3289999808*trueLog n:ℝ):ℂ)) := by
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
end RHBatch01DirichletExponent
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000
set_option backward.isDefEq.respectTransparency false
open Complex
namespace RHBatch01DirichletArithmetic
open RHBatch01LogData RHBatch01GammaArithmetic RHBatch01ExpEnclosure RHBatch01FixedPoint
lemma phaseInput_eq (n : Nat) : (compute n).phaseInput=
    RHBatch01GammaPhaseTarget.input (compute n).phase (compute n).period := rfl
lemma negative_eq (n : Nat) : (compute n).negative=
    RHBatch01GammaPhaseTarget.negative (compute n).phase (compute n).period := by
  apply Bool.eq_iff_iff.mpr
  simp only [compute,RHBatch01GammaPhaseTarget.negative,RHBatch01GammaPhaseTarget.residual,decide_eq_true_eq]
lemma expInput_eq (n : Nat) : (compute n).expInput=(-(compute n).realPart).toNat/256 := rfl
lemma expSeed_eq (n : Nat) : (compute n).expSeed=RHBatch01NegativeExp.seed D (compute n).expInput := rfl
lemma cos_eq (n : Nat) : (compute n).cos=
    cosNumerator D (compute n).phaseInput*D/RHBatch01ExpEnclosure.denominator D := by
  change (phaseCS (compute n).phaseInput).1=_
  rw [RHBatch01GammaArithmetic.phaseCS_eq]
lemma sin_eq (n : Nat) : (compute n).sin=
    sinNumerator D (compute n).phaseInput*D/RHBatch01ExpEnclosure.denominator D := by
  change (phaseCS (compute n).phaseInput).2=_
  rw [RHBatch01GammaArithmetic.phaseCS_eq]
lemma amplitude_eq (n : Nat) : (compute n).amplitude=
    iter D (RHBatch01NegativeExp.seed D (compute n).expInput) 8 := by
  change (List.range 8).foldl (fun z _ => z*z/D) (compute n).expSeed=_
  rw [RHBatch01GammaArithmetic.range_iteration,expSeed_eq]
lemma realPart_eq (n : Nat) : (compute n).realPart=(-(loga n:Int))/2 := rfl
lemma phase_eq (n : Nat) : (compute n).phase= -3289999808*(loga n:Int) := rfl
lemma rounded_real (n : Nat) : (compute n).gammaRe=
    (RHBatch01MomentArithmetic.rawPair (compute n)).1/(D:Int)^8 := rfl
lemma rounded_imag (n : Nat) : (compute n).gammaIm=
    (RHBatch01MomentArithmetic.rawPair (compute n)).2/(D:Int)^8 := by
  simp only [compute,RHBatch01MomentArithmetic.rawPair,decide_eq_true_eq,mul_ite]
end RHBatch01DirichletArithmetic
end
section
set_option autoImplicit false
set_option maxHeartbeats 0
open Complex
namespace RHBatch01ChirpDFT
noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((Real.pi*x:ℝ)*I)
lemma phase_norm (x : ℝ) : ‖phase x‖=1 := by rw [phase,Complex.norm_exp];simp
lemma phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
lemma chirp_factorization (N x y : ℝ) :
    phase (-2*x*y/N)=phase (-x^2/N)*phase (-y^2/N)*phase ((x-y)^2/N) := by
  rw [←phase_add,←phase_add]
  congr 1
  ring
noncomputable def dft {N : Nat} (a : Fin N→ℂ) (n : Fin N) : ℂ :=
  ∑ m : Fin N, a m*phase (-2*(m.val:ℝ)*(n.val:ℝ)/(N:ℝ))
lemma dft_chirp {N : Nat} (a : Fin N→ℂ) (n : Fin N) :
    dft a n=phase (-(n.val:ℝ)^2/(N:ℝ))*
      ∑ m : Fin N, (a m*phase (-(m.val:ℝ)^2/(N:ℝ)))*
        phase (((n.val:ℝ)-(m.val:ℝ))^2/(N:ℝ)) := by
  unfold dft
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [show -2*(m.val:ℝ)*(n.val:ℝ)/(N:ℝ)= -2*(n.val:ℝ)*(m.val:ℝ)/(N:ℝ) by ring,
    chirp_factorization]
  ring
lemma dft_error {N : Nat} (a b : Fin N→ℂ) (ε : ℝ)
    (he : ∀ m, ‖a m-b m‖≤ε) (n : Fin N) :
    ‖dft a n-dft b n‖≤(N:ℝ)*ε := by
  unfold dft
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ m : Fin N, ‖a m*phase (-2*(m.val:ℝ)*(n.val:ℝ)/(N:ℝ))-
        b m*phase (-2*(m.val:ℝ)*(n.val:ℝ)/(N:ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ m : Fin N, ε := by
      apply Finset.sum_le_sum
      intro m hm
      rw [←sub_mul,norm_mul,phase_norm,mul_one]
      exact he m
    _ = _ := by simp
lemma product_error (a b a' b' : ℂ) (A B εa εb : ℝ)
    (hA : ‖a'‖≤A) (hB : ‖b‖≤B) (ha : ‖a-a'‖≤εa) (hb : ‖b-b'‖≤εb)
    (hεa : 0≤εa) (hεb : 0≤εb) :
    ‖a*b-a'*b'‖≤εa*B+A*εb := by
  calc
    _ = ‖(a-a')*b+a'*(b-b')‖ := by congr 1;ring
    _ ≤ ‖(a-a')*b‖+‖a'*(b-b')‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul ha hB (norm_nonneg _) hεa)
        (mul_le_mul hA hb (norm_nonneg _) (le_trans (norm_nonneg _) hA))
end RHBatch01ChirpDFT
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000
open Complex
namespace RHBatch01DirichletWeight
open RHBatch01DirichletArithmetic RHBatch01DirichletLoga RHBatch01DirichletExponent RHBatch01LogData
noncomputable def amplitude (n : Nat) : ℂ := ((compute n).amplitude:ℂ)/(D:ℂ)
noncomputable def phase (n : Nat) : ℂ :=
  RHBatch01SignedPhase.sign (compute n).negative (RHBatch01ExpEnclosure.approximation D (compute n).phaseInput)^8
noncomputable def trueAmplitude (n : Nat) : ℂ := Complex.exp (((-trueLog n/2:ℝ):ℂ))
noncomputable def truePhase (n : Nat) : ℂ := Complex.exp (I*((-3289999808*trueLog n:ℝ):ℂ))
lemma guarded_components (n : Nat) (hg:RHBatch01DirichletArithmetic.guard n (compute n)=true) :
    ‖amplitude n-trueAmplitude n‖≤3/10^32 ∧ ‖phase n-truePhase n‖≤5/10^27 := by
  have h:=hg
  simp only [RHBatch01DirichletArithmetic.guard,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨hbase,he,hlo,hhi,_,_⟩
  simp only [RHBatch01GammaGuards.guard,decide_eq_true_eq] at hbase
  rcases hbase with ⟨hr,_,hk,hPhase,hExp,hcos,hsin,hSeed,_,hAmp⟩
  have hki:|((compute n).period:ℝ)|≤10000000000 := by
    have hh:((compute n).period.natAbs:ℝ)≤10000000000 := by exact_mod_cast hk
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hh
  have hneg:=RHBatch01GammaArithmetic.exp_guard D (compute n).expInput (by rw [←expSeed_eq];exact hSeed)
  have ha:=RHBatch01GammaAmplitude.target_error (compute n).realPart hr (compute n).expInput
    (expInput_eq n) hExp hneg
  have ha':‖amplitude n-Complex.exp ((compute n).realPart/(D:ℂ))‖≤2/10^32 := by
    unfold amplitude
    rw [amplitude_eq]
    simpa only [D,Nat.cast_pow,Nat.cast_ofNat] using ha
  rw [RHBatch01DirichletArithmetic.cos_eq] at hcos
  rw [RHBatch01DirichletArithmetic.sin_eq] at hsin
  have hp:=RHBatch01GammaPhaseTarget.target_error (compute n).phase (compute n).period hki
    (by simpa only [←phaseInput_eq n,D] using hPhase)
    (by simpa only [←phaseInput_eq n,D] using hcos)
    (by simpa only [←phaseInput_eq n,D] using hsin)
  simp only [←phaseInput_eq n,←negative_eq n] at hp
  have hp':‖phase n-Complex.exp (I*((compute n).phase/(D:ℂ)))‖≤3/10^35 := hp
  have hrr:=real_error n he ⟨hlo,hhi⟩
  have hir:=phase_error n he ⟨hlo,hhi⟩
  have htrue:‖trueAmplitude n‖≤1 := by
    unfold trueAmplitude
    rw [Complex.norm_exp,Complex.ofReal_re]
    apply Real.exp_le_one_iff.mpr
    linarith [true_nonnegative n hlo]
  have hdiff:‖((compute n).realPart:ℂ)/(D:ℂ)-(((-trueLog n/2:ℝ):ℂ))‖≤1/10^36 := by
    rw [show ((compute n).realPart:ℂ)/(D:ℂ)-(((-trueLog n/2:ℝ):ℂ))=
      ((((compute n).realPart:ℝ)/D-(-trueLog n/2):ℝ):ℂ) by push_cast;rfl,
      Complex.norm_real,Real.norm_eq_abs]
    exact hrr
  have hex:=RHBatch01ExpPerturbation.exp_error (((-trueLog n/2:ℝ):ℂ))
    (((compute n).realPart:ℂ)/(D:ℂ)) (hdiff.trans (by norm_num))
  have hex':‖Complex.exp ((compute n).realPart/(D:ℂ))-trueAmplitude n‖≤2/10^36 := by
    rw [norm_sub_rev]
    exact hex.trans ((mul_le_mul (mul_le_mul_of_nonneg_left htrue (by norm_num)) hdiff (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have hphase:=RHBatch01ExpEnclosure.phase_lipschitz (((compute n).phase:ℝ)/D) (-3289999808*trueLog n)
  have hphase':‖Complex.exp (I*((compute n).phase/(D:ℂ)))-truePhase n‖≤4/10^27 := by
    have hh:=hphase.trans hir
    simpa only [truePhase,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast,mul_comm] using hh
  constructor
  · exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ha' hex')).trans (by norm_num)
  · exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hp' hphase')).trans (by norm_num)
noncomputable def approximation (n : Nat) : ℂ :=
  (((compute n).gammaRe:ℂ)+((compute n).gammaIm:ℂ)*I)/(D:ℂ)
lemma raw_eq (n : Nat) : RHBatch01MomentArithmetic.raw (compute n)=amplitude n*phase n := by
  rw [RHBatch01MomentArithmetic.raw_gamma]
  unfold amplitude phase RHBatch01SignedPhase.sign RHBatch01ExpEnclosure.approximation
  rw [RHBatch01DirichletArithmetic.cos_eq,RHBatch01DirichletArithmetic.sin_eq]
lemma amplitude_norm (n : Nat) (hg:RHBatch01DirichletArithmetic.guard n (compute n)=true) :
    ‖amplitude n‖≤1 := by
  have h:=hg
  simp only [RHBatch01DirichletArithmetic.guard,Bool.and_eq_true,decide_eq_true_eq] at h
  have hb:=h.1
  simp only [RHBatch01GammaGuards.guard,decide_eq_true_eq] at hb
  have ha:(compute n).amplitude≤D := hb.2.2.2.2.2.2.2.2.2
  unfold amplitude
  rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact (div_le_one (by norm_num [D] : (0:ℝ)<D)).mpr (by exact_mod_cast ha)
lemma raw_error (n : Nat) (hg:RHBatch01DirichletArithmetic.guard n (compute n)=true) :
    ‖RHBatch01MomentArithmetic.raw (compute n)-trueAmplitude n*truePhase n‖≤1/10^25 := by
  have h:=guarded_components n hg
  have hp:‖truePhase n‖=1 := by simp [truePhase,Complex.norm_exp]
  have he:=RHBatch01ChirpDFT.product_error (trueAmplitude n) (truePhase n) (amplitude n) (phase n)
    1 1 (3/10^32) (5/10^27) (amplitude_norm n hg) hp.le
    (by simpa only [norm_sub_rev] using h.1) (by simpa only [norm_sub_rev] using h.2)
    (by norm_num) (by norm_num)
  rw [raw_eq,norm_sub_rev]
  exact he.trans (by norm_num)
lemma component_round (R : Int) :
    |(R:ℝ)/(D:ℝ)^9-((R/(D:Int)^8:Int):ℝ)/(D:ℝ)|≤1/(D:ℝ) := by
  have h:=RHBatch01DyadicRounding.int_division_error R (D^8) (by norm_num [D])
  have he:(R:ℝ)/(D:ℝ)^9-((R/(D:Int)^8:Int):ℝ)/(D:ℝ)=
    ((R:ℝ)/(D:ℝ)^8-((R/(D:Int)^8:Int):ℝ))/(D:ℝ) := by ring
  rw [he,abs_div,abs_of_pos (by norm_num [D] : (0:ℝ)<D)]
  exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_pow,Int.natCast_pow] using h) (by norm_num [D])
lemma rounding (n : Nat) : ‖RHBatch01MomentArithmetic.raw (compute n)-approximation n‖≤2/(D:ℝ) := by
  let r:=(RHBatch01MomentArithmetic.rawPair (compute n)).1
  let j:=(RHBatch01MomentArithmetic.rawPair (compute n)).2
  have hr:=component_round r
  have hi:=component_round j
  have he:RHBatch01MomentArithmetic.raw (compute n)-approximation n=
    (((r:ℝ)/(D:ℝ)^9-((r/(D:Int)^8:Int):ℝ)/(D:ℝ):ℝ):ℂ)+
    (((j:ℝ)/(D:ℝ)^9-((j/(D:Int)^8:Int):ℝ)/(D:ℝ):ℝ):ℂ)*I := by
    unfold RHBatch01MomentArithmetic.raw RHBatch01MomentArithmetic.value approximation
    rw [RHBatch01DirichletArithmetic.rounded_real,RHBatch01DirichletArithmetic.rounded_imag]
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  exact (add_le_add hr hi).trans_eq (by ring)
lemma enclosure (n : Nat) (hg:RHBatch01DirichletArithmetic.guard n (compute n)=true) :
    ‖approximation n-Complex.exp (-(1/2+I*(3289999808:ℂ))*(trueLog n:ℂ))‖≤2/10^25 := by
  rw [true_weight_eq]
  have h1:=rounding n
  have h2:=raw_error n hg
  rw [norm_sub_rev] at h1
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans (by norm_num [D])
end RHBatch01DirichletWeight

end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open Complex
namespace RHBatch01DirichletBin
open RHBatch01LogData RHBatch01DirichletArithmetic RHBatch01DirichletLoga
noncomputable def trueDelta (n : Nat) : ℝ := 512*trueLog n/(2*Real.pi)-(bin n:ℝ)
lemma pi_error : |(RHBatch01GammaArithmetic.P:ℝ)/10^50-Real.pi|≤1/10^50 := by
  have h:=RHBatch01PiSeed.seed50
  change (RHBatch01GammaArithmetic.P:ℝ)/10^50≤Real.pi ∧ Real.pi≤((RHBatch01GammaArithmetic.P:ℝ)+1)/10^50 at h
  rw [abs_le]
  constructor <;> linarith
lemma loga_bound (n : Nat) (hg:RHBatch01DirichletArithmetic.guard n (compute n)=true) :
    |(loga n:ℝ)/D|≤256 := by
  have h:=hg
  simp only [RHBatch01DirichletArithmetic.guard,Bool.and_eq_true,decide_eq_true_eq] at h
  have hb:=h.1
  simp only [RHBatch01GammaGuards.guard,decide_eq_true_eq] at hb
  have hr:=hb.2.1
  rw [realPart_eq] at hr
  have hl:loga n≤256*D := by
    clear h hg hb
    omega
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num [D] : (0:ℝ)≤D))]
  exact (div_le_iff₀ (by norm_num [D] : (0:ℝ)<D)).mpr (by exact_mod_cast hl)
lemma rounding (n : Nat) :
    |(delta n:ℝ)/D-(512*(loga n:ℝ)/D/(2*((RHBatch01GammaArithmetic.P:ℝ)/10^50))-(bin n:ℝ))|≤1/(D:ℝ) := by
  let H:Int:=512*(loga n:Int)*10^50-2*(RHBatch01GammaArithmetic.P:Int)*(D:Int)*(bin n:Int)
  have h:=RHBatch01DyadicRounding.int_division_error H (2*RHBatch01GammaArithmetic.P) (by decide)
  have he:(delta n:ℝ)/D-(512*(loga n:ℝ)/D/(2*((RHBatch01GammaArithmetic.P:ℝ)/10^50))-(bin n:ℝ))=
      -(((H:ℝ)/(2*RHBatch01GammaArithmetic.P)-((H/(2*(RHBatch01GammaArithmetic.P:Int)):Int):ℝ))/(D:ℝ)) := by
    unfold delta H
    push_cast
    field_simp [show (D:ℝ)≠0 by norm_num [D],show (RHBatch01GammaArithmetic.P:ℝ)≠0 by norm_num [RHBatch01GammaArithmetic.P]]
    <;> ring
  rw [he,abs_neg,abs_div,abs_of_pos (by norm_num [D] : (0:ℝ)<D)]
  exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_mul,Nat.cast_ofNat,Int.natCast_mul] using h) (by norm_num [D])
lemma enclosure (n : Nat) (hg:RHBatch01DirichletArithmetic.guard n (compute n)=true) :
    |trueDelta n-(delta n:ℝ)/D|≤1/10^33 := by
  have h:=hg
  simp only [RHBatch01DirichletArithmetic.guard,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl:=loga_error n h.2.1 ⟨h.2.2.1,h.2.2.2.1⟩
  have hm:=loga_bound n hg
  let p:ℝ:=(RHBatch01GammaArithmetic.P:ℝ)/10^50
  have hp:3<p := by norm_num [p,RHBatch01GammaArithmetic.P]
  have hpi:3<Real.pi:=Real.pi_gt_three
  have he:512*trueLog n/(2*Real.pi)-512*(loga n:ℝ)/D/(2*p)=
      512*(trueLog n-(loga n:ℝ)/D)/(2*Real.pi)+
      (512*((loga n:ℝ)/D)*(p-Real.pi))/(2*Real.pi*p) := by
    field_simp
    <;> ring
  have h1:|512*(trueLog n-(loga n:ℝ)/D)/(2*Real.pi)|≤512*(1/10^36:ℝ)/6 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<512),abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hl (by norm_num)) (by norm_num) (by linarith)
  have h2:|(512*((loga n:ℝ)/D)*(p-Real.pi))/(2*Real.pi*p)|≤512*256*(1/10^50:ℝ)/18 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<512),abs_of_pos (by positivity : (0:ℝ)<2*Real.pi*p)]
    have hnum:=mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) pi_error (abs_nonneg _) (by norm_num : (0:ℝ)≤512*256)
    exact div_le_div₀ (by positivity) hnum (by norm_num) (by nlinarith only [hp,hpi])
  have h3:|512*trueLog n/(2*Real.pi)-512*(loga n:ℝ)/D/(2*p)|≤
      512*(1/10^36:ℝ)/6+512*256*(1/10^50:ℝ)/18 := by
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hr:=rounding n
  have heq:trueDelta n-(delta n:ℝ)/D=
      (512*trueLog n/(2*Real.pi)-512*(loga n:ℝ)/D/(2*p))+
      ((512*(loga n:ℝ)/D/(2*p)-(bin n:ℝ))-(delta n:ℝ)/D) := by unfold trueDelta;ring
  rw [heq]
  rw [abs_sub_comm] at hr
  exact ((abs_add_le _ _).trans (add_le_add h3 hr)).trans (by norm_num [D])
end RHBatch01DirichletBin
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
open Complex
namespace RHBatch01DirichletBin
open RHBatch01LogData RHBatch01DirichletArithmetic
lemma trueDelta_half (n : Nat) (hg:RHBatch01DirichletArithmetic.guard n (compute n)=true)
    (hmargin:2*(delta n).natAbs+2^100≤D) : |trueDelta n|≤1/2 := by
  have h:=enclosure n hg
  have hr:(2:ℝ)*|(delta n:ℝ)|+(2:ℝ)^100≤D := by
    have hh:(2:ℝ)*((delta n).natAbs:ℝ)+(2:ℝ)^100≤D := by exact_mod_cast hmargin
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hh
  have hd:(0:ℝ)<D := by norm_num [D]
  have hq:|(delta n:ℝ)/D|≤1/2-1/10^30 := by
    rw [abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    norm_num [D] at hr ⊢
    linarith
  have ht:=abs_sub_le (trueDelta n) ((delta n:ℝ)/D) 0
  simp only [sub_zero] at ht
  linarith
lemma power_succ (n k : Nat) : power n (k+1)=power n k*delta n/(D:Int) := by
  unfold power
  rw [List.range_succ,List.foldl_append]
  rfl
lemma power_zero (n : Nat) : power n 0=(D:Int) := rfl
lemma power_error (n k : Nat) (hg:RHBatch01DirichletArithmetic.guard n (compute n)=true)
    (hmargin:2*(delta n).natAbs+2^100≤D) :
    |(power n k:ℝ)/D-(trueDelta n)^k|≤(k:ℝ)*(1/10^32) := by
  have ht:=trueDelta_half n hg hmargin
  have hd:(0:ℝ)<D := by norm_num [D]
  have hdelta:|(delta n:ℝ)/D|≤1/2 := by
    have h:=hmargin
    have hr:(2:ℝ)*|(delta n:ℝ)|≤D := by
      have hh:2*(delta n).natAbs≤D:=by omega
      have hh':(2:ℝ)*((delta n).natAbs:ℝ)≤D:=by exact_mod_cast hh
      simpa only [Nat.cast_natAbs,Int.cast_abs] using hh'
    rw [abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (by linarith)
  induction k with
  | zero => simp [power_zero,hd.ne']
  | succ k ih =>
    have hr:=RHBatch01DyadicRounding.int_division_error (power n k*delta n) D (by norm_num [D])
    have hround:|(power n (k+1):ℝ)/D-((power n k:ℝ)/D)*((delta n:ℝ)/D)|≤1/(D:ℝ) := by
      rw [power_succ]
      have he:((power n k*delta n/(D:Int):Int):ℝ)/D-((power n k:ℝ)/D)*((delta n:ℝ)/D)=
          -((((power n k*delta n:Int):ℝ)/D-((power n k*delta n/(D:Int):Int):ℝ))/D) := by push_cast;ring
      rw [he,abs_neg,abs_div,abs_of_pos hd]
      exact div_le_div_of_nonneg_right hr hd.le
    have htp:|(trueDelta n)^k|≤1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (by linarith)
    have hdif:=enclosure n hg
    have heq:((power n k:ℝ)/D)*((delta n:ℝ)/D)-(trueDelta n)^(k+1)=
        ((power n k:ℝ)/D-(trueDelta n)^k)*((delta n:ℝ)/D)+
        (trueDelta n)^k*((delta n:ℝ)/D-trueDelta n) := by rw [pow_succ];ring
    have hmul:|((power n k:ℝ)/D)*((delta n:ℝ)/D)-(trueDelta n)^(k+1)|≤
        (k:ℝ)*(1/10^32)*(1/2)+1/10^33 := by
      rw [heq]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_sub_comm ((delta n:ℝ)/D) (trueDelta n)]
      exact add_le_add (mul_le_mul ih hdelta (abs_nonneg _) (by positivity))
        ((mul_le_mul htp hdif (abs_nonneg _) (by norm_num)).trans_eq (by ring))
    exact ((abs_sub_le ((power n (k+1):ℝ)/D) (((power n k:ℝ)/D)*((delta n:ℝ)/D)) ((trueDelta n)^(k+1))).trans (add_le_add hround hmul)).trans (by
      push_cast
      norm_num [D]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) k])
end RHBatch01DirichletBin
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
open Complex
namespace RHBatch01DirichletCoefficient
open RHBatch01LogData RHBatch01DirichletArithmetic RHBatch01DirichletLoga RHBatch01DirichletBin
noncomputable def trueWeight (n : Nat) : ℂ := Complex.exp (-(1/2+I*(3289999808:ℂ))*(trueLog n:ℂ))
noncomputable def proposed (n k : Nat) : ℂ :=
  (((coefficient n k).1:ℂ)+((coefficient n k).2:ℂ)*I)/(D:ℂ)
lemma trueWeight_norm (n : Nat) (hg:RHBatch01DirichletArithmetic.guard n (compute n)=true) : ‖trueWeight n‖≤1 := by
  have h:=hg
  simp only [RHBatch01DirichletArithmetic.guard,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl:=RHBatch01DirichletExponent.true_nonnegative n h.2.2.1
  unfold trueWeight
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  simp only [neg_mul,mul_re,neg_re,add_re,div_re,one_re,one_im,I_re,I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,zero_div,zero_add,add_zero] 
  norm_num
  linarith
lemma floor_component (a : Int) :
    |(a:ℝ)/(D:ℝ)^2-((a/(D:Int):Int):ℝ)/(D:ℝ)|≤1/(D:ℝ) := by
  have h:=RHBatch01DyadicRounding.int_division_error a D (by norm_num [D])
  have he:(a:ℝ)/(D:ℝ)^2-((a/(D:Int):Int):ℝ)/(D:ℝ)=
    ((a:ℝ)/D-((a/(D:Int):Int):ℝ))/(D:ℝ) := by ring
  rw [he,abs_div,abs_of_pos (by norm_num [D] : (0:ℝ)<D)]
  exact div_le_div_of_nonneg_right h (by norm_num [D])
lemma rounding (n k : Nat) :
    ‖RHBatch01DirichletWeight.approximation n*((power n k:ℂ)/(D:ℂ))-proposed n k‖≤2/(D:ℝ) := by
  let r:=(compute n).gammaRe*power n k
  let j:=(compute n).gammaIm*power n k
  have hr:=floor_component r
  have hi:=floor_component j
  have he:RHBatch01DirichletWeight.approximation n*((power n k:ℂ)/(D:ℂ))-proposed n k=
      (((r:ℝ)/(D:ℝ)^2-((r/(D:Int):Int):ℝ)/(D:ℝ):ℝ):ℂ)+
      (((j:ℝ)/(D:ℝ)^2-((j/(D:Int):Int):ℝ)/(D:ℝ):ℝ):ℂ)*I := by
    unfold RHBatch01DirichletWeight.approximation proposed coefficient r j
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  exact (add_le_add hr hi).trans_eq (by ring)
lemma enclosure (n k : Nat) (hk:k<24)
    (hg:RHBatch01DirichletArithmetic.guard n (compute n)=true)
    (hmargin:2*(delta n).natAbs+2^100≤D) :
    ‖proposed n k-trueWeight n*((trueDelta n:ℂ)^k)‖≤1/10^24 := by
  have hw:=RHBatch01DirichletWeight.enclosure n hg
  change ‖RHBatch01DirichletWeight.approximation n-trueWeight n‖≤2/10^25 at hw
  have hp:=power_error n k hg hmargin
  have hpc:‖(power n k:ℂ)/(D:ℂ)-(trueDelta n:ℂ)^k‖≤(k:ℝ)*(1/10^32) := by
    have he:(power n k:ℂ)/(D:ℂ)-(trueDelta n:ℂ)^k=
        ((((power n k:ℝ)/D)-(trueDelta n)^k:ℝ):ℂ) := by push_cast;rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact hp
  have hkt:(k:ℝ)≤24 := by exact_mod_cast hk.le
  have htn:‖(trueDelta n:ℂ)^k‖≤1 := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) ((trueDelta_half n hg hmargin).trans (by norm_num))
  have hpn:‖(power n k:ℂ)/(D:ℂ)‖≤2 := by
    have h:=norm_sub_le_norm_sub_add_norm_sub ((power n k:ℂ)/(D:ℂ)) ((trueDelta n:ℂ)^k) 0
    simp only [sub_zero] at h
    nlinarith only [h,hpc,htn,hkt,Nat.cast_nonneg (α:=ℝ) k]
  have hm:=RHBatch01ChirpDFT.product_error (RHBatch01DirichletWeight.approximation n)
    ((power n k:ℂ)/(D:ℂ)) (trueWeight n) ((trueDelta n:ℂ)^k)
    1 2 (2/10^25) ((k:ℝ)*(1/10^32)) (trueWeight_norm n hg) hpn hw hpc
    (by norm_num) (by positivity)
  have hr:=rounding n k
  rw [norm_sub_rev] at hr
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hr hm)).trans (by
    norm_num [D]
    nlinarith only [hkt,Nat.cast_nonneg (α:=ℝ) k])
end RHBatch01DirichletCoefficient
end
end RHBatch01DirichletCertifiedCoefficients
theorem solution (n k : Nat) (hn:1 ≤ n ∧ n≤50000) (hk:k<24) :
  let L:ℝ:=Real.log (n:ℝ)+Real.log Real.pi/2
  let d:ℝ:=512*L/(2*Real.pi)-(RHBatch01DirichletArithmetic.bin n:ℝ)
  let c:=RHBatch01DirichletArithmetic.coefficient n k
  ‖((c.1:ℂ)+(c.2:ℂ)*Complex.I)/(2:ℂ)^128-
    Complex.exp (-(1/2+Complex.I*(3289999808:ℂ))*(L:ℂ))*(d:ℂ)^k‖≤1/10^24 ∧
    |d|≤1/2 ∧ RHBatch01DirichletArithmetic.bin n≤928 := by
  have h:=TaoFivePrimes.rh_batch01_height_dirichlet_guards n hn
  have hc:=RHBatch01DirichletCertifiedCoefficients.RHBatch01DirichletCoefficient.enclosure n k hk h.1 h.2.1
  have hd:=RHBatch01DirichletCertifiedCoefficients.RHBatch01DirichletBin.trueDelta_half n h.1 h.2.1
  simp only [RHBatch01DirichletCertifiedCoefficients.RHBatch01DirichletCoefficient.proposed,RHBatch01DirichletCertifiedCoefficients.RHBatch01DirichletCoefficient.trueWeight,
    RHBatch01DirichletCertifiedCoefficients.RHBatch01DirichletBin.trueDelta,RHBatch01DirichletCertifiedCoefficients.RHBatch01DirichletLoga.trueLog,
    RHBatch01LogData.D,Nat.cast_pow,Nat.cast_ofNat] at hc hd
  exact ⟨hc,hd,h.2.2⟩
#print axioms solution
