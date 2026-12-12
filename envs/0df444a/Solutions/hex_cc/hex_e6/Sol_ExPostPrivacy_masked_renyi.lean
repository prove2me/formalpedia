-- Prove2me | solution 1 for ExPostPrivacy.masked_renyi
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:11:56.653315+00:00
-- url     : https://prove2.me/submissions/398fc5da-0a05-40bd-a779-82b1e6b42a74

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
private theorem ex_zero : ex 0 = 1 := by simp [ex]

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


private theorem test_infinite {Z : Type} [MeasurableSpace Z]
    (hab : a.HolderConjugate b) {P Q : Measure (ℕ → Z)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {u : ℝ}
    (h : ∀ (n : ℕ) (f : (ℕ → Z) → ℝ≥0∞), Measurable f →
      (∀ w v, (∀ i, i < n → w i = v i) → f w = f v) →
      (∫⁻ y, f y ∂P) ≤ ex (u*b⁻¹) * (∫⁻ y, f y ^ b ∂Q) ^ b⁻¹) :
    renyiDiv a P Q ≤ (u : EReal) := by
  apply test_renyi hab
  rintro f hf ⟨m,bound⟩
  let μ := P + Q
  let ℱ := Filtration.piLE (X := fun _ : ℕ => Z)
  have he : (⨆ n, ℱ n) = (inferInstance : MeasurableSpace (ℕ → Z)) := by
    apply le_antisymm (iSup_le ℱ.le)
    change (⨆ i : ℕ, MeasurableSpace.comap (fun w : ℕ → Z => w i) _) ≤ _
    apply iSup_le
    intro i
    refine le_trans ?_ (le_iSup ℱ i)
    change MeasurableSpace.comap (fun w : ℕ → Z => w i) _ ≤
      MeasurableSpace.comap (Preorder.restrictLe i) _
    have hc : (fun w : ℕ → Z => w i) =
        (fun v : Set.Iic i → Z => v ⟨i,Set.mem_Iic.mpr le_rfl⟩) ∘ Preorder.restrictLe i := rfl
    rw [hc, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  let F := fun w => (f w).toReal
  have hf' : Measurable F := hf.ennreal_toReal
  have hfi : Integrable F μ := by
    apply Integrable.of_bound hf'.aestronglyMeasurable (m : ℝ)
    exact ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.toReal_mono (by finiteness) (bound w)
  have hm : StronglyMeasurable[⨆ n, ℱ n] F := by rw [he]; exact hf'.stronglyMeasurable
  let G := fun n w => min (ENNReal.ofReal (μ[F | ℱ n] w)) (m : ℝ≥0∞)
  have mg (n : ℕ) : Measurable[ℱ n] (G n) :=
    stronglyMeasurable_condExp.measurable.ennreal_ofReal.min measurable_const
  have mg' (n : ℕ) : Measurable (G n) := (mg n).mono (ℱ.le n) le_rfl
  have ht : ∀ᵐ w ∂μ, Tendsto (fun n => G n w) atTop (𝓝 (f w)) := by
    filter_upwards [hfi.tendsto_ae_condExp (ℱ := ℱ) hm] with w hw
    have H := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hw).min
      (tendsto_const_nhds (x := (m : ℝ≥0∞)))
    have h1 : ENNReal.ofReal (F w) = f w :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by finiteness) (bound w))
    rw [h1, min_eq_left (bound w)] at H
    exact H
  have hP : P ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQ : Q ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have tp : Tendsto (fun n => ∫⁻ w, G n w ∂P) atTop (𝓝 (∫⁻ w, f w ∂P)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => (m : ℝ≥0∞)) mg'
      (fun n => ae_of_all _ fun w => min_le_right _ _) (by simp) (hP.ae_le ht)
  have tq : Tendsto (fun n => ∫⁻ w, (G n w)^b ∂Q) atTop (𝓝 (∫⁻ w, f w ^ b ∂Q)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => (m : ℝ≥0∞) ^ b)
      (fun n => (mg' n).pow_const b)
    · intro n
      exact ae_of_all _ fun w => ENNReal.rpow_le_rpow (min_le_right _ _) hab.symm.nonneg
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.rpow_ne_top_of_nonneg hab.symm.nonneg (by finiteness)
    · filter_upwards [hQ.ae_le ht] with w hw
      exact hw.ennrpow_const _
  refine le_of_tendsto_of_tendsto tp (ENNReal.Tendsto.const_mul (tq.ennrpow_const b⁻¹)
    (Or.inr (ex_fin _))) (Eventually.of_forall fun n => h (n+1) _ (mg' n) ?_)
  intro w v hv
  exact (mg n).dependsOn_of_piLE (fun i hi => hv i (Nat.lt_succ_iff.mpr hi))


private theorem test_dynamic (hab : a.HolderConjugate b) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (c : Ω → ℝ) (hc : Measurable c)
    (hac : P ≪ Q)
    (hd : (∫⁻ y, (P.rnDeriv Q y)^(a-1) *
          ENNReal.ofReal (Real.exp (-((a-1)*((a-1)+1)*c y))) ∂P) ≤ 1)
    (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ex (-((a-1)*c y)) * f y ∂P) ≤ (∫⁻ y, (f y)^b ∂Q) ^ b⁻¹ := by
  let D := P.rnDeriv Q
  let E := fun y => ex (-((a-1)*c y))
  have hE : Measurable E := ((measurable_const.mul hc).neg.exp).ennreal_ofReal
  let H := fun y => D y * E y
  have hH : Measurable H := (Measure.measurable_rnDeriv _ _).mul hE
  have h1 : (∫⁻ y, H y ^ a ∂Q) ≤ 1 := by
    have he (y : Ω) : H y ^ a = D y * (D y ^ (a-1) * ex (-((a-1)*((a-1)+1)*c y))) := by
      unfold H E
      rw [ENNReal.mul_rpow_of_nonneg _ _ hab.nonneg, ex_pow, ← mul_assoc]
      congr 1
      · simpa only [show (1:ℝ)+(a-1)=a by ring, ENNReal.rpow_one] using
          ENNReal.rpow_add_of_nonneg (x := D y) 1 (a-1) zero_le_one (sub_nonneg.mpr hab.lt.le)
      · congr 1
        ring
    simp_rw [he]
    unfold D
    refine (lintegral_rnDeriv_mul hac ?_).trans_le hd
    unfold ex
    fun_prop
  have z := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hab hH.aemeasurable hf.aemeasurable
  refine (lintegral_rnDeriv_mul hac (hE.mul hf).aemeasurable).symm.trans_le ?_
  simp only [Pi.mul_apply]
  simp only [Pi.mul_apply, one_div, H, D, mul_assoc] at z
  refine z.trans ?_
  simpa only [ENNReal.one_rpow, one_mul] using
    mul_le_mul_left (ENNReal.rpow_le_rpow h1 (inv_pos.mpr hab.pos).le) ((∫⁻ y, (f y)^b ∂Q) ^ b⁻¹)

private theorem test_one (hab : a.HolderConjugate b) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (c : Ω → ℝ) (hc : Measurable c)
    {s ρ : ℝ} (hs :
      (∃ v, renyiDiv a P Q ≤ ((v*a : ℝ) : EReal) ∧
        (∀ y, c y = v) ∧ s + v ≤ ρ) ∨
      (P ≪ Q ∧ (∀ᵐ y ∂P, s + c y ≤ ρ) ∧
        (∫⁻ y, (P.rnDeriv Q y)^(a-1) *
          ENNReal.ofReal (Real.exp (-((a-1)*((a-1)+1)*c y))) ∂P) ≤ 1))
    (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ex (-((a-1)*min ρ (s+c y))) * f y ∂P) ≤
      ex (-((a-1)*min ρ s)) * (∫⁻ y, (f y)^b ∂Q) ^ b⁻¹ := by
  have he : ex (-((a-1)*s)) ≤ ex (-((a-1)*min ρ s)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hab.lt.le))))
  refine le_trans ?_ (mul_le_mul_left he _)
  rcases hs with ⟨v,hv,hc',hv'⟩|⟨hac,hv,hm⟩
  · simp_rw [hc',min_eq_right hv']
    rw [lintegral_const_mul' _ _ (ex_fin _)]
    refine (mul_le_mul_right (renyi_test hab hv f hf) _).trans_eq ?_
    rw [← mul_assoc,← ex_add, mul_assoc v, mul_comm a, scale_pow hab]
    ring_nf
  · have hh (y : Ω) : ex (-((a-1)*(s+c y))) =
        ex (-((a-1)*s)) * ex (-((a-1)*c y)) := by rw [← ex_add]; congr 1; ring
    refine le_trans (b := ∫⁻ y, ex (-((a-1)*s)) * (ex (-((a-1)*c y)) * f y) ∂P) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [hv] with y hy
      rw [min_eq_right hy,hh,mul_assoc]
    rw [lintegral_const_mul' _ _ (ex_fin _)]
    exact mul_le_mul_right (test_dynamic hab c hc hac hm f hf) _

private theorem test_mean (hab : a.HolderConjugate b) {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ≥0∞} (mg : Measurable g) (t : ℝ) (h : ∀ y, f y ≤ ex t * g y ^ b⁻¹) :
    (∫⁻ y, f y ∂P) ≤ ex t * (∫⁻ y, g y ∂P)^b⁻¹ := by
  have k := holder_core hab P (fun _ => 1) g measurable_const mg
  simp only [ENNReal.one_rpow, one_mul, lintegral_const, measure_univ, mul_one] at k
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul' _ _ (ex_fin _)]
  exact mul_le_mul_right k _

variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

private theorem first_law (P : Process X R Y) (A : RequestStrategy R Y) (x : X) :
    (interLaw P A x).map (fun w => w 0) = roundKernel P A x 0 isEmptyElim := by
  let m := roundKernel P A x 0 isEmptyElim
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => R × Y)
  have hh : (interLaw P A x).map (Preorder.frestrictLe 0) = m.map e.symm := by
    unfold interLaw Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have he : e ∘ (Preorder.frestrictLe 0 : Path R Y → _) = fun w => w 0 := by
    funext w
    change w (default : Finset.Iic (0 : ℕ)).val = _
    congr 1
  rw [← he, ← Measure.map_map e.measurable (by fun_prop), hh]
  exact e.symm.map_symm_map

private def roundAvg (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) (F : Path R Y → ℝ≥0∞) (w : Path R Y) :=
  ∫⁻ z, F (Function.update w n z) ∂roundKernel P A x n (fun i => w i.val)

private theorem roundAvg_meas (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F) :
    Measurable (roundAvg P A x n F) := by
  let h := fun (w : Path R Y) (i : Fin n) => w i.val
  have hh : Measurable h := measurable_pi_lambda _ fun i => measurable_pi_apply _
  let K := (roundKernel P A x n).comap h hh
  have ht : Measurable (fun p : Path R Y × (R × Y) => F (Function.update p.1 n p.2)) :=
    hF.comp measurable_update'
  exact Measurable.lintegral_kernel_prod_right' (κ := K) ht

private theorem round_disintegrate (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i ≤ n → w i = w' i) → F w = F w') :
    (∫⁻ w, F w ∂interLaw P A x) =
      ∫⁻ w, roundAvg P A x n F w ∂interLaw P A x := by
  let μ := interLaw P A x
  have hμ : IsProbabilityMeasure μ := by unfold μ interLaw; infer_instance
  cases n with
  | zero =>
    let G := fun z : R × Y => F (fun _ => z)
    have hG : Measurable G := hF.comp (measurable_pi_lambda _ fun _ => measurable_id)
    have hG' : F = fun w => G (w 0) := funext fun w => hdep w _ (fun i hi => by
      rw [Nat.eq_zero_of_le_zero hi])
    have hK (w : Path R Y) : roundAvg P A x 0 F w =
        ∫⁻ z, G z ∂roundKernel P A x 0 isEmptyElim := by
      unfold roundAvg
      rw [show (fun i : Fin 0 => w i.val) = (isEmptyElim : Hist R Y 0) from Subsingleton.elim _ _]
      apply lintegral_congr
      intro z
      exact hdep _ _ (fun i hi => by rw [Nat.eq_zero_of_le_zero hi, Function.update_self])
    have : IsProbabilityMeasure (interLaw P A x) := hμ
    simp_rw [hK]
    rw [lintegral_const, measure_univ, mul_one, ← first_law P A x,
       lintegral_map hG (measurable_pi_apply 0), hG']
  | succ n =>
    let H := Finset.Iic n → R × Y
    let pre : Path R Y → H := Preorder.frestrictLe n
    have hpre : Measurable pre := measurable_pi_lambda _ fun i => measurable_pi_apply _
    let K := stepKernel P A x n
    have he : (μ.map pre) ⊗ₘ K = μ.map (fun w => (pre w, w (n+1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => R × Y) (κ := stepKernel P A x)
        (μ₀ := roundKernel P A x 0 isEmptyElim) (a := n)
    let fill := fun (p : H × (R × Y)) i => if hi : i ≤ n then
        p.1 ⟨i,Finset.mem_Iic.mpr hi⟩ else p.2
    have hf : Measurable fill := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i ≤ n
      · simp only [fill,dif_pos hi]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [fill,dif_neg hi]
        exact measurable_snd
    let G := F ∘ fill
    have hG : Measurable G := hF.comp hf
    have hval (w : Path R Y) (z : R × Y) : G (pre w,z) = F (Function.update w (n+1) z) := by
      apply hdep
      intro i hi
      by_cases hl : i ≤ n
      · simp only [fill,dif_pos hl,Function.update_of_ne (show i ≠ n+1 by omega)]
        rfl
      · have : i = n+1 := by omega
        subst i
        simp [fill]
    have hEq := Measure.lintegral_compProd (μ := μ.map pre) (κ := K) hG
    rw [he, lintegral_map hG (hpre.prodMk (measurable_pi_apply _)),
      lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := K) hG) hpre] at hEq
    simp_rw [hval,Function.update_eq_self] at hEq
    exact hEq

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem admit_congr {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    {n : ℕ} (w v : Path R Y) (he : ∀ i, i < n → w i = v i)
    (hr : (w n).1 = (v n).1) : allowed g n w ↔ allowed g n v := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply hp
  apply Prod.ext
  · exact funext (fun j => he j.val (j.isLt.trans_le hi))
  rcases hi.eq_or_lt with h|h
  · subst i
    exact hr
  exact congrArg Prod.fst (he i h)

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem mask_congr {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    {n : ℕ} (w v : Path R Y) (he : ∀ i, i < n → w i = v i) :
    ∀ i, i < n → mask g w i = mask g v i := by
  intro i hi
  have ha := admit_congr hp (n := i) w v (fun j hj => he j (hj.trans hi))
    (congrArg Prod.fst (he i hi))
  by_cases hw : allowed g i w
  · simp only [mask,if_pos hw,if_pos (ha.mp hw),he i hi]
  · simp only [mask,if_neg hw,if_neg (mt ha.mpr hw)]

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem mask_update {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (w : Path R Y) (n : ℕ) (z : R × Y) :
    ∀ i, i < n → mask g (Function.update w n z) i = mask g w i :=
  mask_congr hp _ _ (fun _i hi => Function.update_of_ne hi.ne _ _)

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem masked_previous {g : Gate R Y}
    {n : ℕ} {w v : Path R Y} (he : ∀ i, i < n → mask g w i = mask g v i)
    (ha : allowed g n w) :
    (∀ i, i < n → w i = v i) := by
  intro i hi
  have hx : allowed g i w := fun j hj => ha j (hj.trans hi.le)
  have hh := he i hi
  by_cases hv : allowed g i v <;> simp [mask,hx,hv] at hh
  exact hh

private theorem roundAvg_dep (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    {g : Gate R Y} (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (n : ℕ) {F : Path R Y → ℝ≥0∞}
    (hdep : ∀ w w', (∀ i, i < n+1 → mask g w i = mask g w' i) → F w = F w') :
    ∀ w w', (∀ i, i < n → mask g w i = mask g w' i) →
      roundAvg P A x n F w = roundAvg P A x n F w' := by
  intro w v he
  have hpre (z z' : R × Y) :
      ∀ i, i < n → mask g (Function.update w n z) i = mask g (Function.update v n z') i :=
    fun i hi => (mask_update hp w n z i hi).trans
      ((he i hi).trans (mask_update hp v n z' i hi).symm)
  by_cases hh : ∀ i, i < n → w i = v i
  · have hhist : (fun i : Fin n => w i.val) = fun i : Fin n => v i.val :=
      funext fun i => hh _ i.isLt
    unfold roundAvg
    rw [hhist]
    apply lintegral_congr
    intro z
    apply hdep
    apply mask_congr hp
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · simp
    · simp [Function.update_of_ne hl.ne,hh i hl]
  · have hsame (z z' : R × Y) : F (Function.update w n z) = F (Function.update v n z') := by
      have hw := hpre z z'
      apply hdep
      intro i hi
      by_cases hl : i < n
      · exact hw _ hl
      have : i = n := by omega
      subst i
      have hdiff : ¬ ∀ j, j < n → Function.update w n z j = Function.update v n z' j := by
        intro h
        exact hh fun j hj => by simpa [Function.update_of_ne hj.ne] using h j hj
      have hn : ¬ allowed g n (Function.update w n z) :=
        fun h => hdiff (masked_previous hw h)
      have hn' : ¬ allowed g n (Function.update v n z') :=
        fun h => hdiff (fun j hj => (masked_previous (fun i hi => (hw i hi).symm) h j hj).symm)
      simp [mask,hn,hn']
    have hw (z : R × Y) : F (Function.update w n z) = F (Function.update v n (w n)) :=
      hsame _ _
    have hv (z : R × Y) : F (Function.update v n z) = F (Function.update v n (w n)) :=
      (hsame (w n) z).symm.trans (hsame _ _)
    unfold roundAvg
    simp_rw [hw,hv]
    simp

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem context_update (w : Path R Y) (n : ℕ) (z : R × Y) :
    context n (Function.update w n z) = ((fun i => w i.val),z.1) := by
  apply Prod.ext
  · exact funext fun i => Function.update_of_ne i.isLt.ne _ _
  · simp [context]



private def disc (a ρ : ℝ) (c : Charge R Y) (n : ℕ) (w : Path R Y) : ℝ≥0∞ :=
  ex (-((a-1)*min ρ (paid c n w)))

private theorem disc_m (a ρ : ℝ) (c : Charge R Y) (n : ℕ) :
    Measurable (disc a ρ c n) := by
  have hpaid : Measurable (paid c n) := by
    apply Finset.measurable_fun_sum
    intro i _
    have hc : Measurable (context (R := R) (Y := Y) i) :=
      (measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)).prodMk (measurable_pi_apply i).fst
    exact (c.meas i).comp (hc.prodMk (measurable_pi_apply i).snd)
  exact (measurable_const.mul (measurable_const.min hpaid)).neg.exp.ennreal_ofReal

private theorem paid_dep (c : Charge R Y) (n : ℕ) {w v : Path R Y} (he : ∀ i, i < n → w i = v i) :
    paid c n w = paid c n v := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hc : context i w = context i v :=
    Prod.ext (funext fun j => he j.val (j.isLt.trans h)) (congrArg Prod.fst (he i h))
  rw [hc,he i h]

private theorem test_round (hab : a.HolderConjugate b)
    (P : Process X R Y) (A : RequestStrategy R Y) (x x' : X) (c : Charge R Y) (g : Gate R Y)
    (ρ : ℝ)
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (hs : ∀ n w, allowed g n w →
      let h := context n w
      let U := (P.rule n h).law x
      let V := (P.rule n h).law x'
      let e := c.val n h
      (∃ v, renyiDiv a U V ≤ ((v*a : ℝ) : EReal) ∧
        (∀ y, e y = v) ∧ paid c n w + v ≤ ρ) ∨
      (U ≪ V ∧ (∀ᵐ y ∂U, paid c n w + e y ≤ ρ) ∧
        (∫⁻ y, (U.rnDeriv V y)^(a-1) *
          ENNReal.ofReal (Real.exp (-((a-1)*((a-1)+1)*e y))) ∂U) ≤ 1))
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i < n+1 → mask g w i = mask g w' i) → F w = F w')
    (w : Path R Y) :
    roundAvg P A x n (fun v => disc a ρ c (n+1) v * F v) w ≤
      disc a ρ c n w * (roundAvg P A x' n (fun v => (F v)^b) w)^b⁻¹ := by
  have := A.isMarkov n
  unfold roundAvg roundKernel
  have mf : Measurable (fun z : R × Y => (F (Function.update w n z))^b) :=
    (hF.pow_const b).comp (measurable_update w)
  rw [Kernel.lintegral_compProd _ _ _
      (f := fun z => disc a ρ c (n+1) (Function.update w n z) * F (Function.update w n z))
      (((disc_m a ρ c (n+1)).mul hF).comp (measurable_update w)),
    Kernel.lintegral_compProd _ _ _ (f := fun z => (F (Function.update w n z))^b) mf]
  let old : Hist R Y n := fun i => w i.val
  have mg : Measurable (fun r => ∫⁻ y, (F (Function.update w n (r,y)))^b
      ∂mechKernel P x' n (old,r)) :=
    Measurable.lintegral_kernel_prod_right'
      (κ := (mechKernel P x' n).comap (fun r => (old,r)) (measurable_const.prodMk measurable_id)) mf
  apply test_mean hab mg (-((a-1)*min ρ (paid c n w)))
  intro r
  let h : Hist R Y n × R := (old,r)
  let u := fun y : Y => Function.update w n (r,y)
  have hu (y : Y) : context n (u y) = h := context_update w _ _
  have had (y : Y) : allowed g n (u y) ↔ allowed g n (u (w n).2) :=
    admit_congr hp _ _ (fun i hi => by simp [u,Function.update_of_ne hi.ne]) (by simp [u])
  have hcost (y : Y) : paid c n (u y) = paid c n w :=
    paid_dep c n (fun i hi => Function.update_of_ne hi.ne _ _)
  have hnext (y : Y) : paid c (n+1) (u y) = paid c n w + c.val n h y := by
    rw [← hcost y]
    simp only [paid, Finset.sum_range_succ,hu]
    simp [u]
  have : IsProbabilityMeasure ((P.rule n h).law x) := (P.rule n h).isProb x
  have : IsProbabilityMeasure ((P.rule n h).law x') := (P.rule n h).isProb x'
  change (∫⁻ y, disc a ρ c (n+1) (u y) * F (u y) ∂(P.rule n h).law x) ≤
    disc a ρ c n w * (∫⁻ y, (F (u y))^b ∂(P.rule n h).law x')^b⁻¹
  unfold disc
  simp_rw [hnext]
  by_cases ha : allowed g n (u (w n).2)
  · have hdw := hs n _ ha
    rw [hu,hcost] at hdw
    exact test_one hab (c.val n h) ((c.meas n).comp (measurable_const.prodMk measurable_id)) hdw
      (fun y => F (u y)) (hF.comp ((measurable_update w).comp (measurable_const.prodMk measurable_id)))
  · have hr (y : Y) : ¬ allowed g n (u y) := mt (had y).mp ha
    have he (y : Y) : F (u y) = F (u (w n).2) := by
      apply hdep
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · subst i
        simp [mask,hr]
      exact (mask_update hp w n (r,y) i h).trans (mask_update hp w n (r,(w n).2) i h).symm
    let v := F (u (w n).2)
    have hrhs : (∫⁻ y, (F (u y))^b ∂(P.rule n h).law x')^b⁻¹ = v := by
      have hh : (fun y => F (u y)^b) = fun _ => v ^ b := funext fun y => congrArg (· ^ b) (he y)
      rw [hh, lintegral_const, measure_univ, mul_one, ENNReal.rpow_rpow_inv hab.symm.pos.ne']
    rw [hrhs]
    refine le_trans (b := ∫⁻ _y, disc a ρ c n w * v ∂(P.rule n h).law x) ?_ (by simp [disc])
    apply lintegral_mono
    intro y
    have hh : min ρ (paid c n w) ≤ min ρ (paid c n w + c.val n h y) :=
      min_le_min le_rfl (le_add_of_nonneg_right (c.pos n h y))
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hab.lt.le))))) (he y).le

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (P : Process X R Y)
    (A : RequestStrategy R Y) (x x' : X) (c : Charge R Y) (g : Gate R Y)
    (ρ a : ℝ) (hr : 0 ≤ ρ) (ha : 1 < a)
    (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (hs : ∀ n w, allowed g n w →
      let h := context n w
      let U := (P.rule n h).law x
      let V := (P.rule n h).law x'
      let e := c.val n h
      (∃ v, ZCDPtoGDP.Sharp.renyiDiv a U V ≤ ((v*a : ℝ) : EReal) ∧
        (∀ y, e y = v) ∧ paid c n w + v ≤ ρ) ∨
      (U ≪ V ∧ (∀ᵐ y ∂U, paid c n w + e y ≤ ρ) ∧
        (∫⁻ y, (U.rnDeriv V y)^(a-1) *
          ENNReal.ofReal (Real.exp (-((a-1)*((a-1)+1)*e y))) ∂U) ≤ 1)) :
    ZCDPtoGDP.Sharp.renyiDiv a (output P A g x) (output P A g x') ≤ ((ρ*a : ℝ) : EReal) := by
  let b := a.conjExponent
  have hab : a.HolderConjugate b := Real.HolderConjugate.conjExponent ha
  have hmask : Measurable (mask g) := by
    apply measurable_pi_lambda
    intro n
    have hset : MeasurableSet {w | allowed g n w} := by
      simp only [allowed, Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hm i
    exact Measurable.ite hset (measurable_inl.comp (measurable_pi_apply n)) measurable_const
  have hprob (z : X) : IsProbabilityMeasure (interLaw P A z) := by unfold interLaw; infer_instance
  have hprob' (z : X) : IsProbabilityMeasure (output P A g z) :=
    Measure.isProbabilityMeasure_map hmask.aemeasurable
  have main (n : ℕ) (F : Path R Y → ℝ≥0∞) (hF : Measurable F)
      (hdep : ∀ w w', (∀ i, i < n → mask g w i = mask g w' i) → F w = F w') :
      (∫⁻ w, disc a ρ c n w * F w ∂interLaw P A x) ≤
        (∫⁻ w, F w ^ b ∂interLaw P A x')^b⁻¹ := by
    induction n generalizing F with
    | zero =>
      obtain ⟨v⟩ := nonempty_of_isProbabilityMeasure (interLaw P A x)
      have he : F = fun _ => F v := funext fun w => hdep w v (by intro i hi; omega)
      rw [he]
      simp [disc, paid, min_eq_right hr, ex_zero, ENNReal.rpow_rpow_inv hab.symm.pos.ne']
    | succ n ih =>
      have hf' : ∀ w w', (∀ i, i ≤ n → w i = w' i) → F w = F w' := by
        intro w w' h
        exact hdep _ _ (mask_congr hp _ _ (fun i hi => h i (Nat.le_of_lt_succ hi)))
      have hw' : ∀ w w', (∀ i, i ≤ n → w i = w' i) →
          disc a ρ c (n+1) w * F w = disc a ρ c (n+1) w' * F w' := by
        intro w w' h
        unfold disc
        rw [paid_dep c (n+1) (w := w) (v := w') (fun i hi => h i (Nat.le_of_lt_succ hi)),hf' _ _ h]
      let G := fun w => (F w)^b
      have mg : Measurable G := hF.pow_const _
      have gd : ∀ w w', (∀ i, i < n+1 → mask g w i = mask g w' i) → G w = G w' :=
        fun w w' h => congrArg (· ^ b) (hdep w w' h)
      have gdp : ∀ w w', (∀ i, i ≤ n → w i = w' i) → G w = G w' :=
        fun w w' h => congrArg (· ^ b) (hf' w w' h)
      let B := roundAvg P A x' n G
      have mb : Measurable B := roundAvg_meas P A x' n mg
      have bd := roundAvg_dep P A x' hp n gd
      have H := ih (fun w => B w ^ b⁻¹) (mb.pow_const _)
        (fun w v h => congrArg (· ^ b⁻¹) (bd w v h))
      simp only [ENNReal.rpow_inv_rpow hab.symm.pos.ne'] at H
      change _ ≤ (∫⁻ w, G w ∂interLaw P A x') ^ b⁻¹
      rw [round_disintegrate P A x n (F := fun w => disc a ρ c (n+1) w * F w)
        ((disc_m a ρ c (n+1)).mul hF) hw', round_disintegrate P A x' n mg gdp]
      exact (lintegral_mono (test_round hab P A x x' c g ρ hp hs n hF hdep)).trans H
  apply test_infinite hab
  intro n f hf dep
  have h := main n (f ∘ mask g) (hf.comp hmask) (fun w w' h => dep _ _ h)
  unfold output
  rw [lintegral_map hf hmask, lintegral_map (hf.pow_const b) hmask]
  have h1 (w : Path R Y) : ex (-((a-1)*ρ)) ≤ disc a ρ c n w :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ha.le))))
  have h2 : ex (-((a-1)*ρ)) * (∫⁻ w, f (mask g w) ∂interLaw P A x) ≤
      (∫⁻ w, f (mask g w)^b ∂interLaw P A x')^b⁻¹ := by
    rw [← lintegral_const_mul' _ _ (ex_fin _)]
    exact (lintegral_mono (fun w => mul_le_mul_left (h1 w) (f (mask g w)))).trans h
  apply (ENNReal.mul_le_mul_iff_right (ex_pos (-((a-1)*ρ))).ne' (ex_fin _)).mp
  rw [← mul_assoc, ← ex_add, mul_assoc ρ, mul_comm a, scale_pow hab, mul_comm ρ,
    neg_add_cancel, ex_zero, one_mul]
  exact h2

