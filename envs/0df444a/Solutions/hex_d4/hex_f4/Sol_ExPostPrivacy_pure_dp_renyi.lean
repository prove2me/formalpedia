-- Prove2me | solution 1 for ExPostPrivacy.pure_dp_renyi
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:16:40.159633+00:00
-- url     : https://prove2.me/submissions/3a64bf17-fb4a-4c70-98f8-54ca55d2cc0f

import Theorems.hex_60.hex_d8.Thm_ZCDPtoGDP_Sharp_Aux_rr_zcdp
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



private theorem tanh_bound (x : ℝ) (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  let f := fun y : ℝ => y * Real.cosh y - Real.sinh y
  have hf (y : ℝ) : HasDerivAt f (y * Real.sinh y) y := by
    convert ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub
      (Real.hasDerivAt_sinh y) using 1 <;> first | rfl | ring
  have h : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : 0 ≤ y := interior_subset hy
    rw [(hf y).deriv]
    exact mul_nonneg hy' (Real.sinh_nonneg_iff.mpr hy')
  rw [Real.tanh_eq_sinh_div_cosh,div_le_iff₀ (Real.cosh_pos x)]
  simpa [f] using h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

private theorem prob_rr (t : ℝ) : IsProbabilityMeasure (bern (Real.sigmoid t)) := by
  constructor
  simp only [bern,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (Real.sigmoid_nonneg t) (sub_nonneg.mpr (Real.sigmoid_le_one t)),
    add_sub_cancel,ENNReal.ofReal_one]

private def blend {Y : Type} [MeasurableSpace Y] (p : ℝ) (A B : Measure Y) : Measure Y :=
  ENNReal.ofReal p • A + ENNReal.ofReal (1-p) • B

private theorem blend_integral {Y : Type} [MeasurableSpace Y] (p : ℝ)
    (A B : Measure Y) (f : Y → ℝ≥0∞) :
    (∫⁻ y, f y ∂blend p A B) = ∫⁻ t, (∫⁻ y, f y ∂(if t then A else B)) ∂bern p := by
  simp [blend,bern,lintegral_add_measure,lintegral_smul_measure]

private theorem blend_renyi {Y : Type} [MeasurableSpace Y] (A B : Measure Y)
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (ε : ℝ) (ha : 1 < a) :
    renyiDiv a (blend (Real.sigmoid ε) A B) (blend (Real.sigmoid (-ε)) A B) ≤
      ((ε * Real.tanh (ε / 2) * a : ℝ) : EReal) := by
  let b := a.conjExponent
  have hab : a.HolderConjugate b := Real.HolderConjugate.conjExponent ha
  have hfin (p : ℝ) : IsFiniteMeasure (blend p A B) := by
    unfold blend
    have : IsFiniteMeasure (ENNReal.ofReal p • A) := A.smul_finite ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (ENNReal.ofReal (1-p) • B) := B.smul_finite ENNReal.ofReal_ne_top
    infer_instance
  have := prob_rr ε
  have := prob_rr (-ε)
  apply test_renyi hab
  intro f hf _
  rw [blend_integral,blend_integral]
  let F := fun t : Bool => ∫⁻ y, f y ∂(if t then A else B)
  have hF : Measurable F := measurable_of_countable _
  refine (renyi_test hab (Aux.rr_zcdp ε a ha).1 F hF).trans ?_
  apply mul_le_mul_right
  apply ENNReal.rpow_le_rpow _ (inv_pos.mpr hab.symm.pos).le
  apply lintegral_mono
  intro t
  let M := if t then A else B
  have : IsProbabilityMeasure M := by unfold M; split <;> infer_instance
  have ht := holder_core hab M (fun _ => 1) (fun y => f y ^ b)
      measurable_const (hf.pow_const b)
  simp only [ENNReal.one_rpow,one_mul,ENNReal.rpow_rpow_inv hab.symm.pos.ne',
    lintegral_const,measure_univ] at ht
  have hu := ENNReal.rpow_le_rpow ht hab.symm.nonneg
  rwa [ENNReal.rpow_inv_rpow hab.symm.pos.ne'] at hu

variable {Y : Type} [MeasurableSpace Y] (U V : Measure Y)
    [IsProbabilityMeasure U] [IsProbabilityMeasure V]

private def rrPiece (k : ℝ≥0∞) : Measure Y := (k-1)⁻¹ • (k • U - V)

private theorem prob_piece {k : ℝ≥0∞} (hk : 1 < k) (hf : k ≠ ⊤) (hv : V ≤ k • U) :
    IsProbabilityMeasure (rrPiece U V k) := by
  constructor
  rw [rrPiece,Measure.smul_apply,smul_eq_mul,Measure.sub_apply MeasurableSet.univ hv,
    Measure.smul_apply,smul_eq_mul,measure_univ,measure_univ,mul_one]
  exact ENNReal.inv_mul_cancel (tsub_pos_of_lt hk).ne' (ENNReal.sub_ne_top hf)

private theorem piece_val {k : ℝ≥0∞} (hk : 1 < k) (hf : k ≠ ⊤) (hv : V ≤ k • U)
    {S : Set Y} (hS : MeasurableSet S) :
    (rrPiece U V k S).toReal =
      (k.toReal-1)⁻¹ * (k.toReal * (U S).toReal - (V S).toReal) := by
  rw [rrPiece,Measure.smul_apply,smul_eq_mul,Measure.sub_apply hS hv,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_sub_of_le hk.le hf, ENNReal.toReal_one,
    ENNReal.toReal_sub_of_le (hv S) (ENNReal.mul_ne_top hf (measure_ne_top U S)),
    Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]

private theorem blend_piece {ε : ℝ} (he : 0 < ε)
    (hu : U ≤ ENNReal.ofReal (Real.exp ε) • V) (hv : V ≤ ENNReal.ofReal (Real.exp ε) • U) :
    let k := ENNReal.ofReal (Real.exp ε)
    U = blend (Real.sigmoid ε) (rrPiece U V k) (rrPiece V U k) := by
  intro k
  have hk : 1 < k := by simpa [k] using he
  have hf : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have := prob_piece U V hk hf hv
  have := prob_piece V U hk hf hu
  ext1 S hS
  have htop (W : Measure Y) [IsProbabilityMeasure W] (p : ℝ) :
      (ENNReal.ofReal p • W) S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  unfold blend
  rw [Measure.add_apply]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top U S)
    (ENNReal.add_ne_top.mpr ⟨htop _ _,htop _ _⟩)).mp
  rw [ENNReal.toReal_add (htop _ _) (htop _ _),Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul, ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sigmoid_nonneg _),← Real.sigmoid_neg,
    ENNReal.toReal_ofReal (Real.sigmoid_nonneg _),piece_val U V hk hf hv hS,
    piece_val V U hk hf hu hS]
  have hsig : Real.sigmoid ε = Real.sigmoid (-ε) * Real.exp ε := by
    simpa only [neg_neg] using (Real.sigmoid_mul_rexp_neg (-ε)).symm
  have hne := (sub_pos.mpr (Real.one_lt_exp_iff.mpr he)).ne'
  rw [hsig,Real.sigmoid_def,neg_neg,show k.toReal = Real.exp ε from ENNReal.toReal_ofReal (Real.exp_pos _).le]
  field_simp
  ring

end

theorem solution {Y : Type} [MeasurableSpace Y] (U V : Measure Y)
    [IsProbabilityMeasure U] [IsProbabilityMeasure V] (ε a : ℝ) (he : 0 ≤ ε) (ha : 1 < a)
    (hu : U ≤ ENNReal.ofReal (Real.exp ε) • V) (hv : V ≤ ENNReal.ofReal (Real.exp ε) • U) :
    renyiDiv a U V ≤ ((ε^2/2 * a : ℝ) : EReal) := by
  rcases he.eq_or_lt with he|he
  · subst ε
    simp only [Real.exp_zero,ENNReal.ofReal_one,one_smul] at hu hv
    have he := le_antisymm hu hv
    subst V
    have h := blend_renyi U U 0 ha
    have hb : blend (Real.sigmoid 0) U U = U := by
      rw [blend,← add_smul,← ENNReal.ofReal_add (Real.sigmoid_nonneg _)
        (sub_nonneg.mpr (Real.sigmoid_le_one _)),add_sub_cancel,ENNReal.ofReal_one,one_smul]
    simpa only [neg_zero,hb,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] using h
  let k := ENNReal.ofReal (Real.exp ε)
  have hk : 1 < k := by simpa [k] using he
  have := prob_piece U V hk ENNReal.ofReal_ne_top hv
  have := prob_piece V U hk ENNReal.ofReal_ne_top hu
  have h1 : U = blend (Real.sigmoid ε) (rrPiece U V k) (rrPiece V U k) := blend_piece U V he hu hv
  have h2 : V = blend (Real.sigmoid (-ε)) (rrPiece U V k) (rrPiece V U k) := by
    refine (blend_piece V U he hv hu).trans ?_
    dsimp only [blend]
    rw [Real.sigmoid_neg, sub_sub_cancel, add_comm]
  have h := blend_renyi (rrPiece U V k) (rrPiece V U k) ε ha
  rw [← h1,← h2] at h
  refine h.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hk' := mul_le_mul_of_nonneg_left (tanh_bound (ε/2) (by linarith)) he.le
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
