-- Prove2me | solution 1 for BernoulliResolventTailRatio.fixed_mean_sharp_extrema
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T16:32:27.897674+00:00
-- url     : https://prove2.me/submissions/6ae13349-950c-4070-8810-b38764aec759

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter
open scoped NNReal
namespace TailExtrema
noncomputable section
private def K (t : ℝ) (c : ℝ≥0) : ℝ := 1/(1+t*(c:ℝ))
private def A (c : ℝ≥0) := K 1 c
private def B (c : ℝ≥0) := ∫ t in (0:ℝ)..1, K t c
private def dK (t : ℝ) (m : ℝ≥0) := (1-t)/((1+(m:ℝ))*(1+t*(m:ℝ))^2)
private def S (m : ℝ≥0) := ∫ t in (0:ℝ)..1, dK t m
private lemma den {t : ℝ} (ht : 0 ≤ t) (c : ℝ≥0) : 0<1+t*(c:ℝ) := by positivity
private lemma den1 (c : ℝ≥0) : 0<1+(c:ℝ) := by positivity
private lemma contK (c : ℝ≥0) : ContinuousOn (fun t => K t c) (Icc 0 1) :=
  continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) fun t ht => (den ht.1 c).ne'
private lemma contD (c : ℝ≥0) : ContinuousOn (fun t => dK t c) (Icc 0 1) :=
  (continuousOn_const.sub continuousOn_id).div (continuousOn_const.mul ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow 2)) fun t ht => mul_ne_zero (den1 c).ne' (pow_ne_zero _ (den ht.1 c).ne')
private lemma k_zero (t : ℝ) : K t 0=1 := by simp [K]
private lemma a_zero : A 0=1 := k_zero _
private lemma b_zero : B 0=1 := by simp [B,k_zero]
private lemma a_pos (c : ℝ≥0) : 0<A c := one_div_pos.mpr (den zero_le_one c)
private lemma a_le_k (c : ℝ≥0) {t : ℝ} (h0 : 0≤t) (h1 : t≤1) : A c≤K t c :=
  one_div_le_one_div_of_le (den h0 c) (add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 c.2))
private lemma a_le_b (c : ℝ≥0) : A c≤B c := by
  have h:=intervalIntegral.integral_mono_on (a:=(0:ℝ)) (b:=1) (μ:=volume) zero_le_one (f:=fun _=>A c) intervalIntegrable_const ((contK c).intervalIntegrable_of_Icc zero_le_one) (fun _ ht => a_le_k c ht.1 ht.2)
  simpa [B] using h
private lemma a_lt_b {c : ℝ≥0} (hc : 0<c) : A c<B c := by
  have h:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a:=(0:ℝ)) (b:=1) zero_lt_one (f:=fun _=>A c) continuousOn_const (contK c) (fun _ ht=>a_le_k c ht.1.le ht.2) (show ∃ t∈Icc (0:ℝ) 1,A c<K t c from ⟨0,⟨le_rfl,zero_le_one⟩,one_div_lt_one_div_of_lt (den (t:=0) le_rfl c) (by simpa using (show (0:ℝ)<(c:ℝ) from hc))⟩)
  simpa [B] using h
private lemma b_le (c : ℝ≥0) : B c≤1 := by
  have h:=intervalIntegral.integral_mono_on (a:=(0:ℝ)) (b:=1) (μ:=volume) zero_le_one ((contK c).intervalIntegrable_of_Icc zero_le_one) (g:=fun _=>(1:ℝ)) intervalIntegrable_const (fun _ ht=> (div_le_one (den ht.1 c)).mpr (le_add_of_nonneg_right (mul_nonneg ht.1 c.2)))
  simpa [B] using h
private lemma anti_b : Antitone B := by
  intro c u h
  apply intervalIntegral.integral_mono_on zero_le_one ((contK u).intervalIntegrable_of_Icc zero_le_one) ((contK c).intervalIntegrable_of_Icc zero_le_one)
  intro t ht;apply one_div_le_one_div_of_le (den ht.1 c);exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (show (c:ℝ)≤u from h) ht.1)
private lemma anti_a : Antitone A := by
  intro c u h;apply one_div_le_one_div_of_le (den zero_le_one c);simpa using (show (c:ℝ)≤u from h)
private def upper (c m : ℝ≥0) (t : ℝ) := (A c*(1+(m:ℝ)))*K t m + ((c:ℝ)-m)*dK t m
private lemma upper_slack (c m : ℝ≥0) (t : ℝ) (ht : 0≤t) : upper c m t-K t c =
    (1-t)*((c:ℝ)-m)^2*(1+t*(1+(c:ℝ)+m))/((1+(m:ℝ))*(1+t*m)^2*(1+c)*(1+t*c)) := by
  have c1:=(den1 c).ne';have m1:=(den1 m).ne';have ct:=(den ht c).ne';have mt:=(den ht m).ne'
  unfold upper A K dK;simp only [one_mul];field_simp;ring
private lemma tangent (c m : ℝ≥0) :
  B c ≤ (A c*(1+(m:ℝ)))*B m + ((c:ℝ)-m)*S m ∧
  (B c = (A c*(1+(m:ℝ)))*B m + ((c:ℝ)-m)*S m ↔ c=m) := by
  let rhs := ∫ t in (0:ℝ)..1, upper c m t
  have eq : rhs=(A c*(1+(m:ℝ)))*B m + ((c:ℝ)-m)*S m := by
    dsimp only [rhs,upper,B,S];rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    · exact ((contK m).const_mul _).intervalIntegrable_of_Icc zero_le_one
    · exact ((contD m).const_mul _).intervalIntegrable_of_Icc zero_le_one
  have cont : ContinuousOn (upper c m) (Icc 0 1) := ((contK m).const_mul _).add ((contD m).const_mul _)
  have le (t : ℝ) (ht : t∈Icc 0 1) : K t c≤upper c m t := by
    apply sub_nonneg.mp;rw [upper_slack _ _ _ ht.1]
    have ht0 : 0≤t := ht.1
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)) (by positivity)) (by positivity)
  rw [←eq];constructor
  · exact intervalIntegral.integral_mono_on zero_le_one ((contK c).intervalIntegrable_of_Icc zero_le_one) (cont.intervalIntegrable_of_Icc zero_le_one) le
  · constructor
    · intro he;by_contra hn
      have neq : (c:ℝ)≠(m:ℝ) := fun h=>hn (Subtype.ext h)
      have pos : K 0 c<upper c m 0 := by
        apply sub_pos.mp;rw [upper_slack _ _ _ le_rfl];have := sq_pos_of_ne_zero (sub_ne_zero.mpr neq);simp only [sub_zero,zero_mul,add_zero,one_pow,mul_one,one_mul];positivity
      exact (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one (contK c) cont (fun t ht=>le t ⟨ht.1.le,ht.2⟩) ⟨0,⟨le_rfl,zero_le_one⟩,pos⟩).ne he
    · rintro rfl;rw [eq];simp [A,K,(den1 c).ne']
private def mix (z a b : ℝ) := (1-z)*a+z*b
private def lowLine (u c : ℝ≥0) (r : ℝ) (t : ℝ) := mix ((c:ℝ)/u) (1-r) (K t u-r*A u) + r*A c
private def G (t : ℝ) (c u : ℝ≥0) := t^2*(c:ℝ)*((u:ℝ)-c)/((1+t*c)*(1+t*u))
private lemma lower_slack {u : ℝ≥0} (hu : 0<u) (c : ℝ≥0) (r t : ℝ) (ht : 0≤t) :
    K t c-lowLine u c r t = (r-1)*G 1 c u + (c:ℝ)*((u:ℝ)-c)*(1-t)*(1+t+t*(c+u))/((1+(c:ℝ))*(1+u)*(1+t*c)*(1+t*u)) := by
  have c1:=(den1 c).ne';have u1:=(den1 u).ne';have ct:=(den ht c).ne';have ut:=(den ht u).ne';have un : (u:ℝ)≠0 := (show (0:ℝ)<(u:ℝ) from hu).ne'
  unfold lowLine mix A K G;simp only [one_pow,one_mul];field_simp;ring
private lemma chord {u c : ℝ≥0} (hu : 0<u) (hc : c≤u) (r : ℝ) (hr : 1≤r) :
   let line := mix ((c:ℝ)/u) (1-r) (B u-r*A u)+r*A c
   line≤B c ∧ (line=B c ↔ c=0 ∨ c=u) := by
  let z := (c:ℝ)/u
  let line := mix z (1-r) (B u-r*A u)+r*A c
  have cont : ContinuousOn (lowLine u c r) (Icc 0 1) := (continuousOn_const.add (((contK u).sub continuousOn_const).const_mul z)).add continuousOn_const
  have eq : (∫ t in (0:ℝ)..1, lowLine u c r t)=line := by
    let f := fun t => K t u-r*A u
    have hk := (contK u).intervalIntegrable_of_Icc (μ:=volume) zero_le_one
    have hf : IntervalIntegrable f volume 0 1 := hk.sub intervalIntegrable_const
    have ef : (∫ t in (0:ℝ)..1,f t)=B u-r*A u := by
      change (∫ t in (0:ℝ)..1,K t u-r*A u)=_
      rw [intervalIntegral.integral_sub hk intervalIntegrable_const];simp [B]
    have hm := hf.const_mul z
    change (∫ t in (0:ℝ)..1, (1-z)*(1-r)+z*f t+r*A c)=_
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hm) intervalIntegrable_const,
      intervalIntegral.integral_add intervalIntegrable_const hm,intervalIntegral.integral_const_mul z f,ef]
    simp [line,mix]
  have cp : 0≤(c:ℝ) := c.2
  have diff : 0≤(u:ℝ)-c := sub_nonneg.mpr hc
  have gp : 0≤G 1 c u := by dsimp [G];positivity
  have le (t : ℝ) (ht:t∈Icc 0 1) : lowLine u c r t≤K t c := by
    apply sub_nonneg.mp;rw [lower_slack hu _ _ _ ht.1]
    have h0:=sub_nonneg.mpr hr;have h1:=sub_nonneg.mpr ht.2;have h2:=ht.1;positivity
  change line≤B c ∧ (line=B c ↔ _)
  rw [←eq];constructor
  · exact intervalIntegral.integral_mono_on zero_le_one (cont.intervalIntegrable_of_Icc zero_le_one) ((contK c).intervalIntegrable_of_Icc zero_le_one) le
  · constructor
    · intro he;by_contra h;push Not at h
      have cpos : (0:ℝ)<(c:ℝ) := show 0<c from lt_of_le_of_ne (by positivity) h.1.symm
      have upos : (0:ℝ)<(u:ℝ)-c := sub_pos.mpr (show c<u from lt_of_le_of_ne hc h.2)
      have pos : lowLine u c r 0<K 0 c := by
        apply sub_pos.mp;rw [lower_slack hu _ _ _ le_rfl];apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr) gp);simp only [sub_zero,zero_mul,add_zero,one_mul,mul_one];positivity
      exact (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one cont (contK c) (fun t ht=>le t ⟨ht.1.le,ht.2⟩) ⟨0,⟨le_rfl,zero_le_one⟩,pos⟩).ne he
    · intro h;rw [eq];rcases h with hz|hz
      · subst c;simp [line,z,mix,a_zero,b_zero]
      · subst c;simp [line,z,mix,(show (u:ℝ)≠0 from (show (0:ℝ)<(u:ℝ) from hu).ne')]

private def ratio (μ : Measure ℝ≥0) := (∫ c,B c ∂μ)/(∫ c,A c ∂μ)
private def endRatio (u : ℝ≥0) (z : ℝ) := mix z 1 (B u)/mix z 1 (A u)
private lemma iA (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Integrable A μ :=
  Integrable.of_bound anti_a.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun c => (Real.norm_of_nonneg (a_pos c).le).le.trans ((a_le_b c).trans (b_le c)))
private lemma iB (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Integrable B μ :=
  Integrable.of_bound anti_b.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun c => (Real.norm_of_nonneg ((a_pos c).le.trans (a_le_b c))).le.trans (b_le c))
private lemma denom (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : 0<∫ c,A c ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun c=>(a_pos c).le) (iA μ)).mpr
  have h : Function.support A=univ := eq_univ_of_forall fun c=>(a_pos c).ne'
  simp [h]

private lemma max_law (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (m : ℝ≥0)
    (hi : Integrable (fun c : ℝ≥0 => (c:ℝ)) μ) (hm : ∫ c : ℝ≥0,(c:ℝ) ∂μ = m) :
    ratio μ≤B m/A m ∧ (ratio μ=B m/A m ↔ ∀ᵐ c ∂μ,c=m) := by
  let g := fun c : ℝ≥0 => (A c*(1+(m:ℝ)))*B m+((c:ℝ)-m)*S m
  have f := ((iA μ).mul_const (1+(m:ℝ))).mul_const (B m)
  have j : Integrable (fun c : ℝ≥0 => ((c:ℝ)-m)*S m) μ := (hi.sub (integrable_const (m:ℝ))).mul_const (S m)
  have ig : Integrable g μ := f.add j
  have upperAE : B ≤ᵐ[μ] g := Eventually.of_forall fun c=>(tangent c m).1
  have gi : ∫ c,g c ∂μ = (B m/A m)*(∫ c,A c ∂μ) := by
    dsimp only [g];rw [integral_add f j];simp only [integral_mul_const,integral_sub hi (integrable_const (m:ℝ)),hm]
    simp [A,K]; ring
  have ma := denom μ
  constructor
  · apply (div_le_iff₀ ma).mpr;rw [←gi];exact integral_mono_ae (iB μ) ig upperAE
  · change (_/_ = _ ↔ _);rw [div_eq_iff ma.ne',←gi,integral_eq_iff_of_ae_le (iB μ) ig upperAE]
    exact ⟨fun h=>h.mono fun c hc=>(tangent c m).2.mp hc,fun h=>h.mono fun c hc=>(tangent c m).2.mpr hc⟩

private lemma mix_pos {z : ℝ} (z0 : 0≤z) (z1 : z≤1) {v : ℝ} (v0 : 0<v) : 0<mix z 1 v := by
  by_cases eq : z=0
  · simp [mix,eq]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr z1) zero_le_one) (mul_pos (lt_of_le_of_ne z0 (Ne.symm eq)) v0)
private lemma er_ge (u : ℝ≥0) {z : ℝ} (z0 : 0≤z) (z1 : z≤1) : 1≤endRatio u z := by
  apply (le_div_iff₀ (mix_pos z0 z1 (a_pos u))).mpr
  dsimp [mix];rw [one_mul];exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (a_le_b u) z0)
private lemma min_law (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (m u : ℝ≥0)
    (hu : 0<u) (mu : m≤u) (hi : Integrable (fun c : ℝ≥0 => (c:ℝ)) μ)
    (hm : ∫ c : ℝ≥0,(c:ℝ) ∂μ = m) (support : ∀ᵐ c ∂μ,c≤u) :
    endRatio u ((m:ℝ)/u)≤ratio μ ∧ (ratio μ=endRatio u ((m:ℝ)/u) ↔ ∀ᵐ c ∂μ,c=0 ∨ c=u) := by
  let z := (m:ℝ)/u;let r := endRatio u z
  let g := fun c : ℝ≥0 => mix ((c:ℝ)/u) (1-r) (B u-r*A u)+r*A c
  have upos : (0:ℝ)<u := hu
  have z0 : 0≤z := div_nonneg m.2 u.2
  have z1 : z≤1 := (div_le_one upos).mpr mu
  have r1 : 1≤r := er_ge u z0 z1
  have hpart:=hi.div_const (u:ℝ)
  have h1 : Integrable (fun c : ℝ≥0 => (1-(c:ℝ)/u)*(1-r)) μ := ((integrable_const (1:ℝ)).sub hpart).mul_const (1-r)
  have h2:=hpart.mul_const (B u-r*A u)
  have h3:=(iA μ).const_mul r
  have h12 : Integrable (fun c : ℝ≥0 => (1-(c:ℝ)/u)*(1-r)+(c:ℝ)/u*(B u-r*A u)) μ := h1.add h2
  have ig : Integrable g μ := (h1.add h2).add h3
  have lowAE : g ≤ᵐ[μ] B := support.mono fun c hc=>(chord hu hc r r1).1
  have gi : ∫ c,g c ∂μ=r*(∫ c,A c ∂μ) := by
    have zero : mix z (1-r) (B u-r*A u)=0 := by
      have h : r*mix z 1 (A u)=mix z 1 (B u) := div_mul_cancel₀ _ (mix_pos z0 z1 (a_pos u)).ne'
      unfold mix at h ⊢;nlinarith
    change (∫ c : ℝ≥0, ((1-(c:ℝ)/u)*(1-r)+(c:ℝ)/u*(B u-r*A u))+r*A c ∂μ) = _
    rw [integral_add h12 h3,integral_add h1 h2]
    simp only [integral_mul_const,integral_const_mul,integral_sub (integrable_const (1:ℝ)) hpart,integral_div,hm]
    simpa [integral_const,mix,z] using congrArg (fun n : ℝ => n+r*(∫ c,A c ∂μ)) zero
  have ma:=denom μ
  constructor
  · apply (le_div_iff₀ ma).mpr;rw [←gi];exact integral_mono_ae ig (iB μ) lowAE
  · change (_/_=r ↔ _);rw [div_eq_iff ma.ne',←gi,eq_comm,integral_eq_iff_of_ae_le ig (iB μ) lowAE]
    constructor
    · intro h;filter_upwards [h,support] with c hit hc;exact (chord hu hc r r1).2.mp hit
    · intro h;filter_upwards [h,support] with c hit hc;exact (chord hu hc r r1).2.mpr hit
private lemma global_law (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    1≤ratio μ ∧ (ratio μ=1 ↔ ∀ᵐ c ∂μ,c=0) := by
  have le : A ≤ᵐ[μ] B := Eventually.of_forall a_le_b
  have eq (c : ℝ≥0) : A c=B c ↔ c=0 := by
    constructor
    · intro h;by_contra hn;exact (a_lt_b (show 0<c from lt_of_le_of_ne (by positivity) (Ne.symm hn))).ne h
    · rintro rfl;simp [a_zero,b_zero]
  have ma:=denom μ
  constructor
  · apply (le_div_iff₀ ma).mpr;rw [one_mul];exact integral_mono_ae (iA μ) (iB μ) le
  · change (_/_=1 ↔ _);rw [div_eq_iff ma.ne',one_mul,eq_comm,integral_eq_iff_of_ae_le (iA μ) (iB μ) le]
    exact ⟨fun h=>h.mono fun c hc=>(eq c).mp hc,fun h=>h.mono fun c hc=>(eq c).mpr hc⟩

private def fixed (m : ℝ≥0) (μ : Measure ℝ≥0) := IsProbabilityMeasure μ ∧ Integrable (fun c : ℝ≥0 => (c:ℝ)) μ ∧ (∫ c : ℝ≥0,(c:ℝ) ∂μ)=m
private lemma hits_one (μ : Measure ℝ≥0) (m : ℝ≥0) (h : fixed m μ) : ratio μ=1 ↔ m=0 := by
  letI := h.1
  have hi:=h.2.1; have hm:=h.2.2
  rw [(global_law μ).2];constructor
  · intro z;apply Subtype.ext
    change (m:ℝ)=0;rw [←hm]
    calc
      _ = ∫ _ : ℝ≥0,(0:ℝ) ∂μ := integral_congr_ae (z.mono fun c hc=>by simp [hc])
      _ = _ := by simp
  · rintro rfl
    have eq := (integral_eq_zero_iff_of_nonneg (fun c : ℝ≥0=>c.2) hi).mp hm
    exact eq.mono fun c hc=>Subtype.ext hc
private def atoms (u : ℝ≥0) (q : ℝ) : Measure ℝ≥0 := ENNReal.ofReal (1-q) • Measure.dirac 0+ENNReal.ofReal q • Measure.dirac u
private lemma atom_prob (u : ℝ≥0) {q : ℝ} (q0 : 0≤q) (q1 : q≤1) : IsProbabilityMeasure (atoms u q) := by
  constructor
  simp [atoms,←ENNReal.ofReal_add (sub_nonneg.mpr q1) q0]
private lemma atom_i (u : ℝ≥0) (q : ℝ) (f : ℝ≥0→ℝ) : Integrable f (atoms u q) :=
  ((integrable_dirac (f:=f) (a:=0) (by simp)).smul_measure (c:=ENNReal.ofReal (1-q)) (by simp)).add_measure
    ((integrable_dirac (a:=u) (by simp)).smul_measure (by simp))
private lemma atom_e (u : ℝ≥0) {q : ℝ} (q0 : 0≤q) (q1 : q≤1) (f : ℝ≥0→ℝ) :
    (∫c,f c ∂atoms u q)=mix q (f 0) (f u) := by
  unfold atoms;rw [integral_add_measure ((integrable_dirac (f:=f) (a:=0) (by simp)).smul_measure (by simp)) ((integrable_dirac (f:=f) (a:=u) (by simp)).smul_measure (by simp))]
  simp [mix,ENNReal.toReal_ofReal (sub_nonneg.mpr q1),ENNReal.toReal_ofReal q0]
private lemma atom_supp (u : ℝ≥0) (q : ℝ) : ∀ᵐ c ∂atoms u q,c=0 ∨ c=u := by
  apply ae_add_measure_iff.mpr;constructor
  · apply Measure.ae_smul_measure;simp
  · apply Measure.ae_smul_measure;simp
private lemma atom_law (m u : ℝ≥0) {q : ℝ} (q0 : 0≤q) (q1 : q≤1) (mean : q*(u:ℝ)=m) : fixed m (atoms u q) :=
  ⟨atom_prob u q0 q1,atom_i _ _ _,by simpa [atom_e u q0 q1,mix] using mean⟩
private lemma atom_ratio (u : ℝ≥0) {q : ℝ} (q0 : 0≤q) (q1 : q≤1) : ratio (atoms u q)=endRatio u q := by
  simp [ratio,endRatio,atom_e u q0 q1,a_zero,b_zero]
private lemma min_full (μ : Measure ℝ≥0) (m u : ℝ≥0) (h : fixed m μ) (mu : m≤u) (s : ∀ᵐ c ∂μ,c≤u) :
    endRatio u ((m:ℝ)/u)≤ratio μ ∧ (ratio μ=endRatio u ((m:ℝ)/u) ↔ ∀ᵐ c ∂μ,c=0 ∨ c=u) := by
  letI:=h.1
  by_cases hu : u=0
  · subst u;have mm : m=0 := le_antisymm mu (by positivity);subst m
    have r := (hits_one μ 0 h).mpr rfl
    have ae := (global_law μ).2.mp r;simp [r,endRatio,mix,ae]
  · exact min_law μ m u (lt_of_le_of_ne (by positivity) (Ne.symm hu)) mu h.2.1 h.2.2 s
private lemma min_witness (m u : ℝ≥0) (mu : m≤u) :
    fixed m (atoms u ((m:ℝ)/u)) ∧ (∀ᵐ c ∂atoms u ((m:ℝ)/u),c=0 ∨ c=u) ∧ ratio (atoms u ((m:ℝ)/u))=endRatio u ((m:ℝ)/u) := by
  let q := (m:ℝ)/u
  have q0 : 0≤q := div_nonneg m.2 u.2
  have q1 : q≤1 := by
    by_cases z : u=0
    · simp [q,z]
    · exact (div_le_one (show (0:ℝ)<(u:ℝ) from lt_of_le_of_ne (by positivity) (fun e=>z (Subtype.ext e.symm)))).mpr mu
  refine ⟨atom_law _ _ q0 q1 ?_,atom_supp _ _,atom_ratio u q0 q1⟩
  by_cases h : u=0
  · subst u;have mm : m=0 := le_antisymm mu (by positivity);simp [q,mm]
  · exact div_mul_cancel₀ _ (fun e=>h (Subtype.ext e))
private lemma approach (m : ℝ≥0) (mp : 0<m) (ε : ℝ) (he : 0<ε) :
    ∃ μ, fixed m μ ∧ 1<ratio μ ∧ ratio μ<1+ε := by
  let q := ε/(2*(1+ε))
  have qpos : 0<q := by dsimp [q];positivity
  have qsmall : q<1 := by apply (div_lt_one (by positivity : 0<2*(1+ε))).mpr;linarith
  let u : ℝ≥0 := ⟨(m:ℝ)/q, div_nonneg m.2 qpos.le⟩
  have mean : q*(u:ℝ)=m := by change q*((m:ℝ)/q)=m;field_simp
  have law := atom_law m u qpos.le qsmall.le mean
  letI:=law.1
  refine ⟨atoms u q,law,lt_of_le_of_ne (global_law _).1 (fun eq=>mp.ne' ((hits_one _ _ law).mp eq.symm)),?_⟩
  rw [atom_ratio u qpos.le qsmall.le];apply (div_lt_iff₀ (mix_pos qpos.le qsmall.le (a_pos u))).mpr
  have B1:=mul_le_mul_of_nonneg_left (b_le u) qpos.le
  have A0:=mul_nonneg qpos.le (a_pos u).le
  have qeq : (1+ε)*q=ε/2 := by dsimp [q];field_simp
  have room : 1<(1+ε)*(1-q) := by nlinarith
  calc
    mix q 1 (B u) ≤ 1 := by dsimp [mix];linarith
    _ < (1+ε)*(1-q) := room
    _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [mix];linarith) (by positivity)
#print axioms max_law
#print axioms min_law
#print axioms global_law
#print axioms tangent
#print axioms chord
end
end TailExtrema

open TailExtrema in
theorem solution :
  let kernel := fun (t : ℝ) (c : ℝ≥0) => 1/(1+t*(c:ℝ))
  let a := kernel 1
  let b := fun c => ∫ t in (0:ℝ)..1,kernel t c
  let R := fun μ : Measure ℝ≥0 => (∫ c,b c ∂μ)/(∫ c,a c ∂μ)
  let good := fun (m : ℝ≥0) (μ : Measure ℝ≥0) => IsProbabilityMeasure μ ∧
    Integrable (fun c : ℝ≥0 => (c:ℝ)) μ ∧ (∫ c : ℝ≥0,(c:ℝ) ∂μ)=m
  let endpoint := fun (u : ℝ≥0) (q : ℝ) => ((1-q)*1+q*b u)/((1-q)*1+q*a u)
  ∀ m : ℝ≥0,
    (∀ μ, good m μ →
      (R μ≤b m/a m ∧ (R μ=b m/a m ↔ ∀ᵐ c ∂μ,c=m)) ∧
      (1≤R μ ∧ (R μ=1 ↔ m=0)) ∧
      ∀ u : ℝ≥0, m≤u → (∀ᵐ c ∂μ,c≤u) →
        endpoint u ((m:ℝ)/u)≤R μ ∧ (R μ=endpoint u ((m:ℝ)/u) ↔ ∀ᵐ c ∂μ,c=0 ∨ c=u)) ∧
    (good m (Measure.dirac m) ∧ R (Measure.dirac m)=b m/a m) ∧
    (∀ u : ℝ≥0, m≤u →
      let q := (m:ℝ)/u
      let ν : Measure ℝ≥0 := ENNReal.ofReal (1-q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac u
      good m ν ∧ (∀ᵐ c ∂ν,c=0 ∨ c=u) ∧ R ν=endpoint u q) ∧
    (0<m → ∀ ε : ℝ,0<ε → ∃ μ,good m μ ∧ 1<R μ ∧ R μ<1+ε) := by
  dsimp only
  intro m
  refine ⟨?_,?_,min_witness m,approach m⟩
  · intro μ h;change fixed m μ at h;letI:=h.1
    exact ⟨max_law μ m h.2.1 h.2.2,⟨(global_law μ).1,hits_one μ m h⟩,fun u=>min_full μ m u h⟩
  · change fixed m (Measure.dirac m) ∧ ratio (Measure.dirac m)=B m/A m
    exact ⟨⟨inferInstance,integrable_dirac (by simp),by simp⟩,by simp [ratio]⟩
#print axioms solution
