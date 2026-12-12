-- Prove2me | solution 1 for ExPostPrivacy.renyi_pi
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:10:39.019049+00:00
-- url     : https://prove2.me/submissions/e5f3f826-59ac-406d-8bfd-6b899d0ed258

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting
open MeasureTheory ProbabilityTheory PrivInfoHier.Main ExPostPrivacy ZCDPtoGDP.Sharp Filter
open scoped ENNReal NNReal ProbabilityTheory Topology
noncomputable section

private def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

private theorem ex_add (s t : ℝ) : ex (s+t) = ex s * ex t := by
  unfold ex
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem ex_pow (s t : ℝ) : ex s ^ t = ex (s*t) := by
  unfold ex
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.exp_mul]

private theorem ex_fin (s : ℝ) : ex s ≠ ⊤ := ENNReal.ofReal_ne_top
private theorem ex_pos (s : ℝ) : 0 < ex s := ENNReal.ofReal_pos.mpr (Real.exp_pos _)

variable {Ω : Type} [MeasurableSpace Ω] {a b : ℝ}
private theorem log_eqv (ha : 1 < a) (r : ℝ) (z : ℝ≥0∞) :
    (((a-1)⁻¹ : ℝ) : EReal) * ENNReal.log z ≤ (r : EReal) ↔ z ≤ ex ((a-1)*r) := by
  have h : 0 < a - 1 := by linarith
  rw [← ENNReal.log_le_log_iff, ex, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  constructor
  · intro he
    have k := mul_le_mul_of_nonneg_left he (EReal.coe_nonneg.mpr h.le)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ h.ne', EReal.coe_one, one_mul, ← EReal.coe_mul] at k
  · intro he
    have k := mul_le_mul_of_nonneg_left he (EReal.coe_nonneg.mpr (inv_pos.mpr h).le)
    rwa [← EReal.coe_mul, inv_mul_cancel_left₀ h.ne'] at k

private theorem holder_core (hab : a.HolderConjugate b) (μ : Measure Ω)
    (f g : Ω → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ y, f y ^ a⁻¹ * g y ^ b⁻¹ ∂μ) ≤ (∫⁻ y, f y ∂μ) ^ a⁻¹ * (∫⁻ y, g y ∂μ) ^ b⁻¹ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hab
    (hf.pow_const a⁻¹).aemeasurable (hg.pow_const b⁻¹).aemeasurable
  simpa only [Pi.mul_apply, one_div, ENNReal.rpow_inv_rpow hab.pos.ne',
    ENNReal.rpow_inv_rpow hab.symm.pos.ne'] using H

private theorem scale_pow (hab : a.HolderConjugate b) : b⁻¹ * a = a-1 := by
  have h := hab.inv_add_inv_eq_one
  rw [show b⁻¹ = 1 - a⁻¹ by linarith, sub_mul, inv_mul_cancel₀ hab.pos.ne', one_mul]

private theorem renyi_test (hab : a.HolderConjugate b) {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {u : ℝ}
    (h : renyiDiv a P Q ≤ (u : EReal)) (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂P) ≤ ex (u*b⁻¹) * (∫⁻ y, (f y)^b ∂Q) ^ b⁻¹ := by
  let μ := P + Q
  let p := P.rnDeriv μ
  let q := Q.rnDeriv μ
  let d := fun y => p y ^ a * q y ^ (1-a)
  have ha := hab.lt
  have hP : P ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQ : Q ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have mp : Measurable p := Measure.measurable_rnDeriv _ _
  have mq : Measurable q := Measure.measurable_rnDeriv _ _
  have md : Measurable d := (mp.pow_const _).mul (mq.pow_const _)
  have hd : (∫⁻ y, d y ∂μ) ≤ ex ((a-1)*u) := (log_eqv ha u _).mp h
  have he := ae_lt_top md (ne_top_of_le_ne_top (ex_fin _) hd)
  rw [← lintegral_rnDeriv_mul hP hf.aemeasurable,
      ← lintegral_rnDeriv_mul hQ (hf.pow_const b).aemeasurable]
  refine le_trans ?_ ((holder_core hab μ d (fun y => q y * f y ^ b) md
    (mq.mul (hf.pow_const _))).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [he,Measure.rnDeriv_ne_top Q μ] with y hy hqy
    change p y * f y ≤ d y ^ a⁻¹ * (q y * f y ^ b) ^ b⁻¹
    by_cases hz : q y = 0
    · have h0 : p y = 0 := by
        by_contra h0
        exact hy.ne (ENNReal.mul_eq_top.mpr (.inl ⟨(ENNReal.rpow_pos_of_nonneg
          (pos_of_ne_zero h0) hab.nonneg).ne', ENNReal.rpow_eq_top_iff.mpr (.inl ⟨hz, by linarith⟩)⟩))
      simp [h0]
    have hmul : d y ^ a⁻¹ * q y ^ b⁻¹ = p y := by
      apply (ENNReal.rpow_left_injective hab.pos.ne')
      dsimp only
      rw [ENNReal.mul_rpow_of_nonneg _ _ hab.nonneg, ENNReal.rpow_inv_rpow hab.pos.ne',
        ← ENNReal.rpow_mul, scale_pow hab]
      unfold d
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hz hqy, show 1-a+(a-1)=0 by ring,
        ENNReal.rpow_zero,mul_one]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hab.symm.pos).le,
        ENNReal.rpow_rpow_inv hab.symm.pos.ne', ← mul_assoc, hmul]
  · have heq : (a-1)*u*a⁻¹ = u*b⁻¹ := by
      rw [← scale_pow hab]
      field_simp [hab.pos.ne']
    apply mul_le_mul_left
    exact (ENNReal.rpow_le_rpow hd (inv_pos.mpr hab.pos).le).trans_eq (by rw [ex_pow, heq])

private theorem test_renyi (hab : a.HolderConjugate b) {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {u : ℝ}
    (h : ∀ f : Ω → ℝ≥0∞, Measurable f → (∃ n : ℕ, ∀ y, f y ≤ n) →
      (∫⁻ y, f y ∂P) ≤ ex (u*b⁻¹) * (∫⁻ y, (f y)^b ∂Q) ^ b⁻¹) :
    renyiDiv a P Q ≤ (u : EReal) := by
  let μ := P + Q
  let p := P.rnDeriv μ
  let q := Q.rnDeriv μ
  have ha : 1 < a := hab.lt
  have hb : 1 < b := hab.symm.lt
  have hP : P ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQ : Q ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have mp : Measurable p := Measure.measurable_rnDeriv _ _
  have mq : Measurable q := Measure.measurable_rnDeriv _ _
  let k := fun y => (p y / q y) ^ (a-1)
  let f := fun (n : ℕ) y => k y ⊓ (n : ℝ≥0∞)
  have mf (n : ℕ) : Measurable (f n) := ((mp.div mq).pow_const _).inf measurable_const
  have mon : Monotone f := fun m n hmn y => inf_le_inf_left _ (Nat.cast_le.mpr hmn)
  have hsup (y : Ω) : (⨆ n, f n y) = k y := by
    simp only [f, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have aux (n : ℕ) : (∫⁻ y, f n y ∂P) ≤ ex ((a-1)*u) := by
    have bound : ∀ y, f n y ≤ n := fun y => inf_le_right
    have comp : (∫⁻ y, f n y ^ b ∂Q) ≤ (∫⁻ y, f n y ∂P) := by
      rw [← lintegral_rnDeriv_mul hP (mf n).aemeasurable, ← lintegral_rnDeriv_mul hQ ((mf n).pow_const b).aemeasurable]
      apply lintegral_mono
      intro y
      have hrs : (f n y) ^ (b-1) ≤ p y / q y := by
        have ht := ENNReal.rpow_le_rpow (show f n y ≤ k y from inf_le_left) (sub_nonneg.mpr hb.le)
        have h1 : (a-1)*(b-1) = 1 := by nlinarith [hab.sub_one_mul_conj]
        simpa only [k, ← ENNReal.rpow_mul, h1, ENNReal.rpow_one] using ht
      have hl := ENNReal.mul_le_of_le_div hrs
      rw [mul_comm] at hl
      dsimp only
      rw [show f n y ^ b = f n y ^ (b-1) * f n y by
        simpa only [sub_add_cancel, ENNReal.rpow_one] using
          (ENNReal.rpow_add_of_nonneg (x := f n y) (b-1) 1 (by linarith) zero_le_one), ← mul_assoc]
      exact mul_le_mul_left hl _
    let z := (∫⁻ y, f n y ∂P)
    have hz : z ≠ ⊤ := ne_top_of_le_ne_top
      (show (∫⁻ _y, (n : ℝ≥0∞) ∂P) ≠ ⊤ by rw [lintegral_const]; finiteness) (lintegral_mono bound)
    by_cases hz0 : z = 0
    · exact hz0.le.trans zero_le
    have hh : z ≤ ex (u*b⁻¹) * z ^ b⁻¹ := (h (f n) (mf n) ⟨n,bound⟩).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow comp (inv_pos.mpr hab.symm.pos).le) _)
    have hh' : z ^ a⁻¹ ≤ ex (u*b⁻¹) := by
      apply (ENNReal.mul_le_mul_iff_left
        (ENNReal.rpow_pos_of_nonneg (pos_of_ne_zero hz0) (inv_pos.mpr hab.symm.pos).le).ne'
        (ENNReal.rpow_ne_top_of_nonneg (inv_pos.mpr hab.symm.pos).le hz)).mp
      rwa [← ENNReal.rpow_add _ _ hz0 hz, hab.inv_add_inv_eq_one, ENNReal.rpow_one]
    have tt := ENNReal.rpow_le_rpow hh' hab.nonneg
    rwa [ENNReal.rpow_inv_rpow hab.pos.ne', ex_pow, mul_assoc, scale_pow hab, mul_comm u] at tt
  apply (log_eqv ha u _).mpr
  have eq (y : Ω) : p y ^ a * q y ^ (1-a) = p y * k y := by
    unfold k
    rw [ENNReal.div_rpow_of_nonneg _ _ (by linarith : 0 ≤ a-1), div_eq_mul_inv,
      ← mul_assoc, show 1-a = -(a-1) by ring, ENNReal.rpow_neg,
      show p y * p y ^ (a-1) = p y ^ a by
        simpa only [show (1:ℝ)+(a-1)=a by ring, ENNReal.rpow_one] using
          (ENNReal.rpow_add_of_nonneg (x := p y) 1 (a-1) zero_le_one (by linarith)).symm]
  change (∫⁻ y, p y ^ a * q y ^ (1-a) ∂μ) ≤ _
  simp_rw [eq]
  have mk : Measurable k := (mp.div mq).pow_const _
  refine (lintegral_rnDeriv_mul hP mk.aemeasurable).trans_le ?_
  simp_rw [← hsup]
  rw [lintegral_iSup mf mon]
  exact iSup_le aux


private theorem renyi_prod {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {K L : Measure Z} [IsProbabilityMeasure K] [IsProbabilityMeasure L]
    {u v : ℝ} (hab : a.HolderConjugate b) (h : renyiDiv a P Q ≤ (u : EReal))
    (hk : renyiDiv a K L ≤ (v : EReal)) :
    renyiDiv a (P.prod K) (Q.prod L) ≤ ((u+v : ℝ) : EReal) := by
  apply test_renyi hab
  intro f hf _
  let F := fun y => ∫⁻ z, f (y,z) ∂K
  have hF : Measurable F := Measurable.lintegral_prod_right' hf
  rw [lintegral_prod f hf.aemeasurable,
      lintegral_prod (fun y => f y ^ b) (hf.pow_const b).aemeasurable]
  refine (renyi_test hab h F hF).trans ?_
  have hi : (∫⁻ y, (F y)^b ∂Q) ≤ ex (v*b⁻¹) ^ b * ∫⁻ y, ∫⁻ z, f (y,z)^b ∂L ∂Q := by
    rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right' (ν := L) (hf.pow_const b))]
    apply lintegral_mono
    intro y
    have hj := ENNReal.rpow_le_rpow (renyi_test hab hk (fun z => f (y,z))
      (hf.comp (measurable_const.prodMk measurable_id))) hab.symm.nonneg
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hab.symm.nonneg, ENNReal.rpow_inv_rpow hab.symm.pos.ne'] at hj
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hi (inv_pos.mpr hab.symm.pos).le) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hab.symm.pos).le,
    ENNReal.rpow_rpow_inv hab.symm.pos.ne', ← mul_assoc, add_mul, ex_add]

private theorem renyi_map {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {u : ℝ} (hab : a.HolderConjugate b) (h : renyiDiv a P Q ≤ (u : EReal))
    (T : Y → Z) (hT : Measurable T) :
    renyiDiv a (P.map T) (Q.map T) ≤ (u : EReal) := by
  apply test_renyi hab
  intro f hf _
  rw [lintegral_map hf hT, lintegral_map (hf.pow_const b) hT]
  exact renyi_test hab h (f ∘ T) (hf.comp hT)

end

theorem solution {d : ℕ} {Y : Type} [MeasurableSpace Y] (a : ℝ) (ha : 1 < a)
    (P Q : Fin d → Measure Y) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (c : Fin d → ℝ) (h : ∀ i, renyiDiv a (P i) (Q i) ≤ (c i : EReal)) :
    renyiDiv a (Measure.pi P) (Measure.pi Q) ≤ ((∑ i, c i : ℝ) : EReal) := by
  let b := a.conjExponent
  have hab : a.HolderConjugate b := Real.HolderConjugate.conjExponent ha
  induction d with
  | zero =>
    apply test_renyi hab
    intro f _ _
    have he : f = fun _ => f isEmptyElim :=
      funext fun w => congrArg f (Subsingleton.elim _ _)
    rw [he]
    simp [ex, ENNReal.rpow_rpow_inv hab.symm.pos.ne']
  | succ d ih =>
    let i : Fin (d+1) := 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => Y) i
    have hp := measurePreserving_piFinSuccAbove (α := fun _ => Y) P i
    have hq := measurePreserving_piFinSuccAbove (α := fun _ => Y) Q i
    have ht := ih (fun j => P (i.succAbove j)) (fun j => Q (i.succAbove j))
      (fun j => c (i.succAbove j)) (fun j => h (i.succAbove j))
    have hr := renyi_map hab (renyi_prod hab (h i) ht) e.symm e.symm.measurable
    rw [i.sum_univ_succAbove c]
    rw [← (hp.symm).map_eq, ← (hq.symm).map_eq]
    exact hr
