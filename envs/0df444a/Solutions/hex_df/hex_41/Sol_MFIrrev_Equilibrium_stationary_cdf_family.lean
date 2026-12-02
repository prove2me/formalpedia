-- Prove2me | solution 1 for MFIrrev.Equilibrium.stationary_cdf_family
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:05:58.381811+00:00
-- url     : https://prove2.me/submissions/c0d4c078-ac7e-45f4-a353-e7f2686608b5

import Mathlib
import Theorems.hex_51.hex_af.Thm_MFIrrev_Equilibrium_roots_4_29
import Theorems.hex_46.hex_de.Thm_MFIrrev_Equilibrium_PiCDF_nondecreasing_solution
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Interval

namespace MFIrrevFam

open MFIrrev.Equilibrium

lemma quad_root (s B R p x : ℝ) (hs : s ≠ 0) (hR2 : R^2 = B^2 + 2*s*p)
    (hx : x * s = -B + R ∨ x * s = -B - R) : s/2*x^2 + B*x - p = 0 := by
  apply mul_left_cancel₀ hs
  rcases hx with hx | hx
  · linear_combination ((x*s + (-B + R))/2 + B) * hx + (1/2 : ℝ) * hR2
  · linear_combination ((x*s + (-B - R))/2 + B) * hx + (1/2 : ℝ) * hR2

/-- Roots of `ϕ₁`: `α₁^±` are roots, `α₁⁺ > 0 > α₁⁻`. -/
lemma alpha_facts (m : Params) (hδ : 0 < m.δ) (hσ0 : 0 < m.σ 0) (hp0 : 0 < m.p 0) :
    phiPoly m 0 (alphaPlus m) = 0 ∧ phiPoly m 0 (alphaMinus m) = 0 ∧
      0 < alphaPlus m ∧ alphaMinus m < 0 := by
  have hs : 0 < m.σ 0 ^ 2 := pow_pos hσ0 2
  have hB0 : 0 < m.δ + m.σ 0 ^ 2 / 2 := by positivity
  have hR2 : Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2
      = (m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0 := Real.sq_sqrt (by positivity)
  have hR0 := Real.sqrt_nonneg ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0)
  have hRB : m.δ + m.σ 0 ^ 2 / 2 < Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) := by
    have : (m.δ + m.σ 0 ^ 2 / 2) ^ 2
        < Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2 := by
      rw [hR2]; have := mul_pos (mul_pos two_pos hs) hp0; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hR0 this
  have hne : m.σ 0 ^ 2 ≠ 0 := hs.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold phiPoly alphaPlus
    exact quad_root _ _ _ _ _ hne hR2 (Or.inl (div_mul_cancel₀ _ hne))
  · unfold phiPoly alphaMinus
    exact quad_root _ _ _ _ _ hne hR2 (Or.inr (div_mul_cancel₀ _ hne))
  · unfold alphaPlus; exact div_pos (by linarith) hs
  · unfold alphaMinus; exact div_neg_of_neg_of_pos (by linarith) hs

lemma factor (s b q ap am : ℝ) (hne : ap ≠ am)
    (hap : s*ap^2 + b*ap - q = 0) (ham : s*am^2 + b*am - q = 0) (θ : ℝ) :
    s*θ^2 + b*θ - q = s*(θ-ap)*(θ-am) := by
  have hb : b = -s*(ap+am) := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hne)
    linear_combination hap - ham
  subst hb
  have hq : q = -s*ap*am := by linear_combination -hap
  subst hq
  ring


/-- `K(d)` of the elimination of (4.31), `d = b₂ - b₁`. -/
noncomputable def Kf (m : Params) (t1 t2 d : ℝ) : ℝ :=
  phiPoly m 0 t1 * (t2 * (Real.exp (alphaPlus m * d) - Real.exp (alphaMinus m * d))
      - (alphaPlus m * Real.exp (alphaPlus m * d) - alphaMinus m * Real.exp (alphaMinus m * d)))
    + phiPoly m 0 t2 * ((alphaPlus m * Real.exp (alphaPlus m * d)
      - alphaMinus m * Real.exp (alphaMinus m * d))
      - t1 * (Real.exp (alphaPlus m * d) - Real.exp (alphaMinus m * d)))

noncomputable def Nf (m : Params) (t1 t2 : ℝ) : ℝ :=
  (t2 - t1) * m.p 1 * piStat m 1 + piStat m 0 * (phiPoly m 0 t1 * t2 - phiPoly m 0 t2 * t1)

noncomputable def Af (m : Params) (t1 t2 d : ℝ) : ℝ := Nf m t1 t2 / Kf m t1 t2 d

noncomputable def B1f (m : Params) (t1 t2 d : ℝ) : ℝ :=
  (t2 * ((Real.exp (alphaPlus m * d) - Real.exp (alphaMinus m * d)) * Af m t1 t2 d - piStat m 0)
    - (alphaPlus m * Real.exp (alphaPlus m * d) - alphaMinus m * Real.exp (alphaMinus m * d))
      * Af m t1 t2 d) / (t2 - t1)

noncomputable def B2f (m : Params) (t1 t2 d : ℝ) : ℝ :=
  ((alphaPlus m * Real.exp (alphaPlus m * d) - alphaMinus m * Real.exp (alphaMinus m * d))
      * Af m t1 t2 d
    - t1 * ((Real.exp (alphaPlus m * d) - Real.exp (alphaMinus m * d)) * Af m t1 t2 d
      - piStat m 0)) / (t2 - t1)

/-- standing facts about the two negative roots -/
structure Roots (m : Params) (t1 t2 : ℝ) : Prop where
  lt12 : t1 < t2
  neg2 : t2 < -1
  r1 : phiBar m t1 = 0
  r2 : phiBar m t2 = 0
  am1 : t1 < alphaMinus m
  am2 : alphaMinus m < t2

lemma Kf_neg (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (t1 t2 : ℝ) (hR : Roots m t1 t2) (d : ℝ) (hd : 0 ≤ d) :
    Kf m t1 t2 d < 0 := by
  obtain ⟨hapr, hamr, hap0, ham0⟩ := alpha_facts m hδ (hσ 0) (hp 0).1
  have hs : 0 < m.σ 0 ^ 2 / 2 := by have := hσ 0; positivity
  have hfac := factor (m.σ 0 ^ 2 / 2) (m.δ + m.σ 0 ^ 2 / 2) (m.p 0) (alphaPlus m) (alphaMinus m)
    (by linarith) hapr hamr
  have ham1 := hR.am1
  have ham2 := hR.am2
  have hn2 := hR.neg2
  have hF1 : 0 < phiPoly m 0 t1 := by
    show 0 < m.σ 0 ^ 2 / 2 * t1 ^ 2 + (m.δ + m.σ 0 ^ 2 / 2) * t1 - m.p 0
    rw [hfac]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs (by linarith)) (by linarith)
  have hF2 : phiPoly m 0 t2 < 0 := by
    show m.σ 0 ^ 2 / 2 * t2 ^ 2 + (m.δ + m.σ 0 ^ 2 / 2) * t2 - m.p 0 < 0
    rw [hfac]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (by linarith)) (by linarith)
  have hEp1 : 1 ≤ Real.exp (alphaPlus m * d) := Real.one_le_exp (mul_nonneg hap0.le hd)
  have hEm1 : Real.exp (alphaMinus m * d) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ham0.le hd)
  have hEm0 : 0 < Real.exp (alphaMinus m * d) := Real.exp_pos _
  unfold Kf
  set Ep := Real.exp (alphaPlus m * d)
  set Em := Real.exp (alphaMinus m * d)
  set ap := alphaPlus m
  set am := alphaMinus m
  have hT1 : t2 * (Ep - Em) - (ap * Ep - am * Em) < 0 := by
    have h1 : 0 < Ep * (ap - t2) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < Em * (t2 - am) := mul_pos hEm0 (by linarith)
    linarith
  have hT2 : 0 < (ap * Ep - am * Em) - t1 * (Ep - Em) := by
    have h1 : Em * (ap - t1) ≤ Ep * (ap - t1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Em * (am - t1) < Em * (ap - t1) := mul_lt_mul_of_pos_left (by linarith) hEm0
    linarith
  have := mul_neg_of_pos_of_neg hF1 hT1
  have := mul_neg_of_neg_of_pos hF2 hT2
  linarith

lemma sys_explicit (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (t1 t2 : ℝ) (hR : Roots m t1 t2) (b1 b2 : ℝ)
    (hb : b1 ≤ b2) :
    Sys431 m b1 b2 t1 t2 (Af m t1 t2 (b2 - b1)) (-Af m t1 t2 (b2 - b1)) (B1f m t1 t2 (b2 - b1))
      (B2f m t1 t2 (b2 - b1)) := by
  have hK := Kf_neg m hδ hσ hp t1 t2 hR (b2 - b1) (sub_nonneg.2 hb)
  have hD : t2 - t1 ≠ 0 := by have := hR.lt12; intro h; linarith
  have hq2 : m.p 1 ≠ 0 := (hp 1).1.ne'
  have hAK : Af m t1 t2 (b2 - b1) * Kf m t1 t2 (b2 - b1) = Nf m t1 t2 := by
    unfold Af; exact div_mul_cancel₀ _ hK.ne
  unfold Sys431 B1f B2f
  set A := Af m t1 t2 (b2 - b1)
  set Ep := Real.exp (alphaPlus m * (b2 - b1))
  set Em := Real.exp (alphaMinus m * (b2 - b1))
  set ap := alphaPlus m
  set am := alphaMinus m
  refine ⟨by ring, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · have h : phiPoly m 0 t1 * (t2 * ((Ep - Em) * A - piStat m 0) - (ap * Ep - am * Em) * A)
        + phiPoly m 0 t2 * ((ap * Ep - am * Em) * A - t1 * ((Ep - Em) * A - piStat m 0))
        = (t2 - t1) * m.p 1 * piStat m 1 := by
      unfold Kf Nf at hAK; linear_combination hAK
    unfold phi1i
    field_simp
    linear_combination h

lemma exp_log_eq (α t a : ℝ) (ht : 0 < t) (ha : 0 < a) :
    Real.exp (α * (Real.log t - Real.log a)) = (a ^ α)⁻¹ * t ^ α := by
  rw [← Real.log_div ht.ne' ha.ne', mul_comm, ← Real.rpow_def_of_pos (div_pos ht ha),
    Real.div_rpow ht.le ha.le]
  ring

lemma tail_int (c1 c2 θ1 θ2 a : ℝ) (ha : 0 < a) (h1 : θ1 < -1) (h2 : θ2 < -1) :
    IntegrableOn (fun t : ℝ => c1 * t ^ θ1 + c2 * t ^ θ2) (Ioi a) ∧
      ∫ t in Ioi a, (c1 * t ^ θ1 + c2 * t ^ θ2)
        = c1 * (-a ^ (θ1 + 1) / (θ1 + 1)) + c2 * (-a ^ (θ2 + 1) / (θ2 + 1)) := by
  have i1 := (integrableOn_Ioi_rpow_of_lt h1 ha).const_mul c1
  have i2 := (integrableOn_Ioi_rpow_of_lt h2 ha).const_mul c2
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_Ioi_rpow_of_lt h1 ha,
    integral_Ioi_rpow_of_lt h2 ha]

lemma mid_int' (π c1 c2 α1 α2 a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (h1 : α1 ≠ -1)
    (h2 : α2 ≠ -1) :
    IntegrableOn (fun t : ℝ => π - c1 * t ^ α1 - c2 * t ^ α2) (Ioc a b) ∧
      ∫ t in Ioc a b, (π - c1 * t ^ α1 - c2 * t ^ α2)
        = π * (b - a) - c1 * ((b ^ (α1 + 1) - a ^ (α1 + 1)) / (α1 + 1))
          - c2 * ((b ^ (α2 + 1) - a ^ (α2 + 1)) / (α2 + 1)) := by
  have h0 : (0 : ℝ) ∉ [[a, b]] := by
    rw [uIcc_of_le hab]; intro h; linarith [h.1]
  have ii1 : IntervalIntegrable (fun t : ℝ => t ^ α1) volume a b :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have ii2 : IntervalIntegrable (fun t : ℝ => t ^ α2) volume a b :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hI : IntervalIntegrable (fun t : ℝ => π - c1 * t ^ α1 - c2 * t ^ α2) volume a b :=
    (intervalIntegrable_const.sub (ii1.const_mul c1)).sub (ii2.const_mul c2)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hI, ?_⟩
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (intervalIntegrable_const.sub (ii1.const_mul c1))
      (ii2.const_mul c2),
    intervalIntegral.integral_sub intervalIntegrable_const (ii1.const_mul c1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨h1, h0⟩),
    integral_rpow (Or.inr ⟨h2, h0⟩), smul_eq_mul]
  ring

lemma calc0' (a0 a1 αp αm θ1 θ2 A1 A2 B1 B2 π1 : ℝ) (ha0 : 0 < a0) (ha01 : a0 ≤ a1)
    (hαp : αp ≠ -1) (hαm : αm ≠ -1) (hθ1 : θ1 < -1) (hθ2 : θ2 < -1)
    (e1 : A1 + A2 = 0)
    (e2 : Real.exp (αp * (Real.log a1 - Real.log a0)) * A1
      + Real.exp (αm * (Real.log a1 - Real.log a0)) * A2 - B1 - B2 = π1)
    (F : ℝ → ℝ)
    (hF : ∀ t, F t = if Real.log t ≤ Real.log a0 then 0
      else if Real.log t < Real.log a1 then
        A1 * Real.exp (αp * (Real.log t - Real.log a0)) + A2 * Real.exp (αm * (Real.log t - Real.log a0))
      else B1 * Real.exp (θ1 * (Real.log t - Real.log a1))
        + B2 * Real.exp (θ2 * (Real.log t - Real.log a1)) + π1) :
    IntegrableOn (fun t => π1 - F t) (Ioi 0) ∧
      ∫ t in Ioi 0, (π1 - F t) =
        A1 * αp * a0 / (1 + αp) * ((a1 / a0) ^ (1 + αp) - 1)
        + A2 * αm * a0 / (1 + αm) * ((a1 / a0) ^ (1 + αm) - 1)
        - B1 * θ1 * a1 / (1 + θ1) - B2 * θ2 * a1 / (1 + θ2) := by
  have ha1 : 0 < a1 := ha0.trans_le ha01
  have e2' := e2
  rw [exp_log_eq _ _ _ ha1 ha0, exp_log_eq _ _ _ ha1 ha0] at e2'
  have P1 : EqOn (fun t => π1 - F t) (fun _ => π1) (Ioc 0 a0) := by
    intro t ht
    simp only
    rw [hF, if_pos (Real.log_le_log ht.1 ht.2)]; ring
  have P2 : EqOn (fun t => π1 - F t)
      (fun t => π1 - A1 * (a0 ^ αp)⁻¹ * t ^ αp - A2 * (a0 ^ αm)⁻¹ * t ^ αm) (Ioc a0 a1) := by
    intro t ht
    have ht0 : 0 < t := ha0.trans ht.1
    simp only
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hF, if_neg (not_le.2 (Real.log_lt_log ha0 (h ▸ ht.1))), if_neg (lt_irrefl _)]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      linear_combination e2'
    · rw [hF, if_neg (not_le.2 (Real.log_lt_log ha0 ht.1)), if_pos (Real.log_lt_log ht0 h),
        exp_log_eq _ _ _ ht0 ha0, exp_log_eq _ _ _ ht0 ha0]
      ring
  have P3 : EqOn (fun t => π1 - F t)
      (fun t => (-B1 * (a1 ^ θ1)⁻¹) * t ^ θ1 + (-B2 * (a1 ^ θ2)⁻¹) * t ^ θ2) (Ioi a1) := by
    intro t ht
    have ht' : a1 < t := ht
    have ht0 : 0 < t := ha1.trans ht'
    have hl : Real.log a1 < Real.log t := Real.log_lt_log ha1 ht'
    have hl0 : Real.log a0 < Real.log t := lt_of_le_of_lt (Real.log_le_log ha0 ha01) hl
    simp only
    rw [hF, if_neg (not_le.2 hl0), if_neg (not_lt.2 hl.le), exp_log_eq _ _ _ ht0 ha1,
      exp_log_eq _ _ _ ht0 ha1]
    ring
  have hmid := mid_int' π1 (A1 * (a0 ^ αp)⁻¹) (A2 * (a0 ^ αm)⁻¹) αp αm a0 a1 ha0 ha01 hαp hαm
  have htail := tail_int (-B1 * (a1 ^ θ1)⁻¹) (-B2 * (a1 ^ θ2)⁻¹) θ1 θ2 a1 ha1 hθ1 hθ2
  have I1 : IntegrableOn (fun t => π1 - F t) (Ioc 0 a0) :=
    ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun P1.symm
      measurableSet_Ioc
  have I2 : IntegrableOn (fun t => π1 - F t) (Ioc a0 a1) :=
    hmid.1.congr_fun P2.symm measurableSet_Ioc
  have I3 : IntegrableOn (fun t => π1 - F t) (Ioi a1) :=
    htail.1.congr_fun P3.symm measurableSet_Ioi
  have hU : Ioi (0 : ℝ) = Ioc 0 a0 ∪ (Ioc a0 a1 ∪ Ioi a1) := by
    rw [Ioc_union_Ioi_eq_Ioi ha01, Ioc_union_Ioi_eq_Ioi ha0.le]
  have hd1 : Disjoint (Ioc (0 : ℝ) a0) (Ioc a0 a1 ∪ Ioi a1) := by
    rw [Ioc_union_Ioi_eq_Ioi ha01]
    exact Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_le.2 h2)
  have hd2 : Disjoint (Ioc a0 a1) (Ioi a1) :=
    Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_le.2 h2)
  refine ⟨by rw [hU]; exact I1.union (I2.union I3), ?_⟩
  rw [hU, setIntegral_union hd1 (measurableSet_Ioc.union measurableSet_Ioi) I1 (I2.union I3),
    setIntegral_union hd2 measurableSet_Ioi I2 I3, setIntegral_congr_fun measurableSet_Ioc P1,
    setIntegral_congr_fun measurableSet_Ioc P2, setIntegral_congr_fun measurableSet_Ioi P3,
    setIntegral_const, hmid.2, htail.2,
    Real.volume_real_Ioc_of_le ha0.le, smul_eq_mul]
  have hu := Real.rpow_pos_of_pos ha0 αp
  have hu' := Real.rpow_pos_of_pos ha0 αm
  have hw1 := Real.rpow_pos_of_pos ha1 θ1
  have hw2 := Real.rpow_pos_of_pos ha1 θ2
  rw [Real.rpow_add_one ha1.ne', Real.rpow_add_one ha0.ne', Real.rpow_add_one ha1.ne',
    Real.rpow_add_one ha0.ne', Real.rpow_add_one ha1.ne', Real.rpow_add_one ha1.ne',
    add_comm 1 αp, add_comm 1 αm, Real.rpow_add_one (div_pos ha1 ha0).ne',
    Real.rpow_add_one (div_pos ha1 ha0).ne', Real.div_rpow ha1.le ha0.le,
    Real.div_rpow ha1.le ha0.le]
  have h1 : αp + 1 ≠ 0 := fun h => hαp (by linarith)
  have h2 : αm + 1 ≠ 0 := fun h => hαm (by linarith)
  have h3 : θ1 + 1 ≠ 0 := by intro h; linarith
  have h4 : θ2 + 1 ≠ 0 := by intro h; linarith
  have h1' : 1 + θ1 ≠ 0 := by intro h; linarith
  have h2' : 1 + θ2 ≠ 0 := by intro h; linarith
  rw [← sub_eq_zero]
  have key : ∀ L R : ℝ, L - R = a0 * (A1 + A2)
      - a1 * ((a0 ^ αp)⁻¹ * a1 ^ αp * A1 + (a0 ^ αm)⁻¹ * a1 ^ αm * A2 - B1 - B2 - π1) →
      L - R = 0 := by
    intro L R h; rw [h, e1, e2']; ring
  apply key
  field_simp
  ring

lemma calc1 (a1 θ1 θ2 B1 B2 f1 f2 π2 : ℝ) (ha1 : 0 < a1) (hθ1 : θ1 < -1) (hθ2 : θ2 < -1)
    (e4 : f1 * B1 + f2 * B2 = π2) (F : ℝ → ℝ)
    (hF : ∀ t, F t = if Real.log t ≤ Real.log a1 then 0
      else -B1 * f1 * Real.exp (θ1 * (Real.log t - Real.log a1))
        - B2 * f2 * Real.exp (θ2 * (Real.log t - Real.log a1)) + π2) :
    IntegrableOn (fun t => π2 - F t) (Ioi 0) ∧
      ∫ t in Ioi 0, (π2 - F t) =
        (B1 * θ1 * f1 / (1 + θ1) + B2 * θ2 * f2 / (1 + θ2)) * a1 := by
  have P1 : EqOn (fun t => π2 - F t) (fun _ => π2) (Ioc 0 a1) := by
    intro t ht
    simp only
    rw [hF, if_pos (Real.log_le_log ht.1 ht.2)]; ring
  have P3 : EqOn (fun t => π2 - F t)
      (fun t => (B1 * f1 * (a1 ^ θ1)⁻¹) * t ^ θ1 + (B2 * f2 * (a1 ^ θ2)⁻¹) * t ^ θ2) (Ioi a1) := by
    intro t ht
    have ht' : a1 < t := ht
    have ht0 : 0 < t := ha1.trans ht'
    simp only
    rw [hF, if_neg (not_le.2 (Real.log_lt_log ha1 ht')), exp_log_eq _ _ _ ht0 ha1,
      exp_log_eq _ _ _ ht0 ha1]
    ring
  have htail := tail_int (B1 * f1 * (a1 ^ θ1)⁻¹) (B2 * f2 * (a1 ^ θ2)⁻¹) θ1 θ2 a1 ha1 hθ1 hθ2
  have I1 : IntegrableOn (fun t => π2 - F t) (Ioc 0 a1) :=
    ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun P1.symm
      measurableSet_Ioc
  have I3 : IntegrableOn (fun t => π2 - F t) (Ioi a1) :=
    htail.1.congr_fun P3.symm measurableSet_Ioi
  have hU : Ioi (0 : ℝ) = Ioc 0 a1 ∪ Ioi a1 := (Ioc_union_Ioi_eq_Ioi ha1.le).symm
  have hd : Disjoint (Ioc (0 : ℝ) a1) (Ioi a1) :=
    Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_le.2 h2)
  refine ⟨by rw [hU]; exact I1.union I3, ?_⟩
  rw [hU, setIntegral_union hd measurableSet_Ioi I1 I3, setIntegral_congr_fun measurableSet_Ioc P1,
    setIntegral_congr_fun measurableSet_Ioi P3, setIntegral_const, htail.2,
    Real.volume_real_Ioc_of_le ha1.le, smul_eq_mul, Real.rpow_add_one ha1.ne',
    Real.rpow_add_one ha1.ne']
  have hw1 := Real.rpow_pos_of_pos ha1 θ1
  have hw2 := Real.rpow_pos_of_pos ha1 θ2
  have h3 : θ1 + 1 ≠ 0 := by intro h; linarith
  have h4 : θ2 + 1 ≠ 0 := by intro h; linarith
  have h1' : 1 + θ1 ≠ 0 := by intro h; linarith
  have h2' : 1 + θ2 ≠ 0 := by intro h; linarith
  rw [← sub_eq_zero]
  have key : ∀ L R : ℝ, L - R = a1 * (π2 - f1 * B1 - f2 * B2) → L - R = 0 := by
    intro L R h; rw [h, ← e4]; ring
  apply key
  field_simp
  ring


lemma alphaPlus_pos (m : Params) (hδ : 0 < m.δ) (hσ0 : 0 < m.σ 0) (hp0 : 0 < m.p 0) :
    0 < alphaPlus m := by
  have hs : 0 < m.σ 0 ^ 2 := pow_pos hσ0 2
  have hB0 : 0 < m.δ + m.σ 0 ^ 2 / 2 := by positivity
  have hR2 : Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2
      = (m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0 := Real.sq_sqrt (by positivity)
  have hR0 := Real.sqrt_nonneg ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0)
  have hRB : m.δ + m.σ 0 ^ 2 / 2 < Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) := by
    have : (m.δ + m.σ 0 ^ 2 / 2) ^ 2
        < Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2 := by
      rw [hR2]; have := mul_pos (mul_pos two_pos hs) hp0; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hR0 this
  unfold alphaPlus; exact div_pos (by linarith) hs

lemma alphaMinus_ne (m : Params) (hδ : 0 < m.δ) (hσ0 : 0 < m.σ 0) (hp0 : 0 < m.p 0) :
    alphaMinus m ≠ -1 := by
  intro h
  have hs : 0 < m.σ 0 ^ 2 := pow_pos hσ0 2
  have hR2 : Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2
      = (m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0 := Real.sq_sqrt (by positivity)
  unfold alphaMinus at h
  rw [div_eq_iff hs.ne'] at h
  have hR : Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0)
      = m.σ 0 ^ 2 - (m.δ + m.σ 0 ^ 2 / 2) := by linarith
  rw [hR] at hR2
  nlinarith

/-- the conditions (4.26) on `F` at log-barriers `b` (forward form) -/
def Sol (m : Params) (b : Fin 2 → ℝ) (F : ℝ → Fin 2 → ℝ) : Prop :=
  (∀ j, Monotone fun z => F z j) ∧
  (∀ j, ∀ z, z < b j → F z j = 0) ∧
  (∀ j, Continuous fun z => F z j) ∧
  (∀ j, ContDiffOn ℝ 1 (fun z => F z j) {b j}ᶜ) ∧
  (∀ j, ContDiffOn ℝ 2 (fun z => F z j) {b 0, b 1}ᶜ) ∧
  (∀ j, ∀ z, b j < z → z ≠ b 0 → z ≠ b 1 →
    m.σ j ^ 2 / 2 * deriv (deriv fun y => F y j) z
      + (m.δ + m.σ j ^ 2 / 2) * deriv (fun y => F y j) z
      + ∑ k, genMat m k j * F z k = 0) ∧
  (∀ j, Tendsto (fun z => F z j) atTop (𝓝 (piStat m j)))

/-- the ordered-case solution `Π` of (4.32) at barriers `a₀ ≤ a₁` -/
noncomputable def Pio (m : Params) (t1 t2 a0 a1 : ℝ) : ℝ → Fin 2 → ℝ :=
  PiCDF m (Real.log a0) (Real.log a1) t1 t2 (Af m t1 t2 (Real.log a1 - Real.log a0))
    (-Af m t1 t2 (Real.log a1 - Real.log a0)) (B1f m t1 t2 (Real.log a1 - Real.log a0))
    (B2f m t1 t2 (Real.log a1 - Real.log a0))

/-- the integrated tails (Corollary 4.7) in the ordered case -/
noncomputable def fm (m : Params) (t1 t2 a0 a1 : ℝ) : Fin 2 → ℝ :=
  ![Af m t1 t2 (Real.log a1 - Real.log a0) * alphaPlus m * a0 / (1 + alphaPlus m)
        * ((a1 / a0) ^ (1 + alphaPlus m) - 1)
      + (-Af m t1 t2 (Real.log a1 - Real.log a0)) * alphaMinus m * a0 / (1 + alphaMinus m)
        * ((a1 / a0) ^ (1 + alphaMinus m) - 1)
      - B1f m t1 t2 (Real.log a1 - Real.log a0) * t1 * a1 / (1 + t1)
      - B2f m t1 t2 (Real.log a1 - Real.log a0) * t2 * a1 / (1 + t2),
    (B1f m t1 t2 (Real.log a1 - Real.log a0) * t1 * phi1i m t1 / (1 + t1)
      + B2f m t1 t2 (Real.log a1 - Real.log a0) * t2 * phi1i m t2 / (1 + t2)) * a1]

lemma ordered (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (t1 t2 : ℝ) (hR : Roots m t1 t2) (a0 a1 : ℝ)
    (ha0 : 0 < a0) (h01 : a0 ≤ a1) :
    Sol m ![Real.log a0, Real.log a1] (Pio m t1 t2 a0 a1) ∧
      ∀ j, IntegrableOn (fun y => piStat m j - Pio m t1 t2 a0 a1 (Real.log y) j) (Ioi 0) ∧
        ∫ y in Ioi 0, (piStat m j - Pio m t1 t2 a0 a1 (Real.log y) j) = fm m t1 t2 a0 a1 j := by
  have hb : Real.log a0 ≤ Real.log a1 := Real.log_le_log ha0 h01
  have hsys := sys_explicit m hδ hσ hp t1 t2 hR _ _ hb
  have h20 : t2 < 0 := by linarith [hR.neg2]
  have hS := PiCDF_nondecreasing_solution m hδ hσ hp _ _ t1 t2 _ _ _ _ hb hR.lt12 h20 hR.r1 hR.r2 hsys
  refine ⟨hS, ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hsys
  have hθ1 : t1 < -1 := hR.lt12.trans hR.neg2
  intro j
  fin_cases j
  · exact calc0' a0 a1 (alphaPlus m) (alphaMinus m) t1 t2 _ _ _ _ (piStat m 0) ha0 h01
      (by have := alphaPlus_pos m hδ (hσ 0) (hp 0).1; intro h; linarith)
      (alphaMinus_ne m hδ (hσ 0) (hp 0).1) hθ1 hR.neg2 e1 e2 _ (fun t => rfl)
  · exact calc1 a1 t1 t2 _ _ (phi1i m t1) (phi1i m t2) (piStat m 1)
      (ha0.trans_le h01) hθ1 hR.neg2 e4 _ (fun t => rfl)

/-- exchange of the two regimes -/
def sw : Fin 2 → Fin 2 := ![1, 0]

lemma sw_sw (j : Fin 2) : sw (sw j) = j := by fin_cases j <;> rfl

/-- parameters with the two regimes exchanged -/
def swP (m : Params) : Params :=
  Params.mk m.δ (fun j => m.σ (sw j)) (fun j => m.p (sw j)) m.ρ m.c m.κ (fun j => m.φ (sw j))
    (fun j => m.ζ (sw j)) m.α

lemma phiBar_sw (m : Params) (θ : ℝ) : phiBar (swP m) θ = phiBar m θ := by
  simp only [phiBar, phiPoly, swP, sw, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

lemma piStat_sw (m : Params) (j : Fin 2) : piStat (swP m) j = piStat m (sw j) := by
  fin_cases j <;>
    simp [piStat, twoStatePi, swP, sw, add_comm]

lemma phi1i_mul (m : Params) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (θ : ℝ) (hr : phiBar m θ = 0) :
    phi1i m θ * phi1i (swP m) θ = 1 := by
  have h0 := (hp 0).1
  have h1 := (hp 1).1
  unfold phiBar at hr
  simp only [phi1i, phiPoly, swP, sw, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hr ⊢
  field_simp
  linear_combination 4 * hr

lemma Sol_sw (m : Params) (c : Fin 2 → ℝ) (G : ℝ → Fin 2 → ℝ) (h : Sol (swP m) c G) :
    Sol m (fun j => c (sw j)) (fun z j => G z (sw j)) := by
  obtain ⟨mo, ze, co, c1, c2, od, li⟩ := h
  have hset : ({c (sw 0), c (sw 1)} : Set ℝ) = {c 0, c 1} := by
    simp only [sw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Set.pair_comm _ _
  refine ⟨fun j => mo (sw j), fun j z hz => ze (sw j) z hz, fun j => co (sw j),
    fun j => c1 (sw j), fun j => ?_, fun j z hz h0 h1 => ?_, fun j => ?_⟩
  · show ContDiffOn ℝ 2 (fun z => G z (sw j)) {c (sw 0), c (sw 1)}ᶜ
    rw [hset]; exact c2 (sw j)
  · have h0' : z ≠ c 1 := h0
    have h1' : z ≠ c 0 := h1
    have := od (sw j) z hz h1' h0'
    fin_cases j <;>
      simp [Fin.sum_univ_two, genMat, swP, sw] at this ⊢ <;> linarith
  · have := li (sw j)
    rwa [piStat_sw, sw_sw] at this

lemma two_neg_roots (t1 t2 t4 s1 s2 : ℝ) (h12 : t1 < t2) (h20 : t2 < 0) (h4 : 0 < t4)
    (P : ℝ → Prop) (hiff : ∀ θ, P θ ↔ θ = t1 ∨ θ = t2 ∨ θ = 0 ∨ θ = t4)
    (hs12 : s1 < s2) (hs20 : s2 < 0) (hP1 : P s1) (hP2 : P s2) : s1 = t1 ∧ s2 = t2 := by
  have c1 : s1 = t1 ∨ s1 = t2 := by
    rcases (hiff s1).1 hP1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; linarith
    · exfalso; linarith
  have c2 : s2 = t1 ∨ s2 = t2 := by
    rcases (hiff s2).1 hP2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; linarith
    · exfalso; linarith
  rcases c1 with h | h <;> rcases c2 with h' | h'
  · exfalso; rw [h, h'] at hs12; exact lt_irrefl _ hs12
  · exact ⟨h, h'⟩
  · exfalso; rw [h, h'] at hs12; linarith
  · exfalso; rw [h, h'] at hs12; exact lt_irrefl _ hs12

lemma roots_both (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0) :
    ∃ t1 t2 : ℝ, Roots m t1 t2 ∧ Roots (swP m) t1 t2 := by
  obtain ⟨t1, t2, t4, h12, h20, h4, hiff, ht1, ht2⟩ := roots_4_29 m hδ hσ hp
  obtain ⟨s1, s2, s4, g12, g20, g4, giff, gs1, gs2⟩ :=
    roots_4_29 (swP m) hδ (fun j => hσ (sw j)) (fun j => hp (sw j))
  have hs1 : phiBar m s1 = 0 := by rw [← phiBar_sw]; exact (giff s1).2 (Or.inl rfl)
  have hs2 : phiBar m s2 = 0 := by rw [← phiBar_sw]; exact (giff s2).2 (Or.inr (Or.inl rfl))
  obtain ⟨e1, e2⟩ := two_neg_roots t1 t2 t4 s1 s2 h12 h20 h4 _ hiff g12 g20 hs1 hs2
  have hr1 : phiBar m t1 = 0 := (hiff t1).2 (Or.inl rfl)
  have hr2 : phiBar m t2 = 0 := (hiff t2).2 (Or.inr (Or.inl rfl))
  have hn2 : t2 < -1 := by
    by_contra h; push_neg at h
    exact hθ t2 h h20 hr2
  rw [e1] at gs1
  rw [e2] at gs2
  exact ⟨t1, t2, ⟨h12, hn2, hr1, hr2, ht1, ht2⟩,
    ⟨h12, hn2, by rw [phiBar_sw]; exact hr1, by rw [phiBar_sw]; exact hr2, gs1, gs2⟩⟩

lemma phi_signs (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (t1 t2 : ℝ) (hR : Roots m t1 t2) :
    0 < phi1i m t1 ∧ phi1i m t2 < 0 := by
  obtain ⟨hapr, hamr, hap0, ham0⟩ := alpha_facts m hδ (hσ 0) (hp 0).1
  have hs : 0 < m.σ 0 ^ 2 / 2 := by have := hσ 0; positivity
  have hfac := factor (m.σ 0 ^ 2 / 2) (m.δ + m.σ 0 ^ 2 / 2) (m.p 0) (alphaPlus m) (alphaMinus m)
    (by linarith) hapr hamr
  have ham1 := hR.am1
  have ham2 := hR.am2
  have hn2 := hR.neg2
  have hF1 : 0 < phiPoly m 0 t1 := by
    show 0 < m.σ 0 ^ 2 / 2 * t1 ^ 2 + (m.δ + m.σ 0 ^ 2 / 2) * t1 - m.p 0
    rw [hfac]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs (by linarith)) (by linarith)
  have hF2 : phiPoly m 0 t2 < 0 := by
    show m.σ 0 ^ 2 / 2 * t2 ^ 2 + (m.δ + m.σ 0 ^ 2 / 2) * t2 - m.p 0 < 0
    rw [hfac]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (by linarith)) (by linarith)
  exact ⟨div_pos hF1 (hp 1).1, div_neg_of_neg_of_pos hF2 (hp 1).1⟩

lemma diag (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (t1 t2 : ℝ) (hR : Roots m t1 t2)
    (hR' : Roots (swP m) t1 t2) (c : ℝ) (hc : 0 < c) (j : Fin 2) :
    fm m t1 t2 c c j = fm (swP m) t1 t2 c c (sw j) := by
  have hz : Real.log c - Real.log c = 0 := sub_self _
  have S := sys_explicit m hδ hσ hp t1 t2 hR (Real.log c) (Real.log c) le_rfl
  have S' := sys_explicit (swP m) hδ (fun j => hσ (sw j)) (fun j => hp (sw j)) t1 t2 hR'
    (Real.log c) (Real.log c) le_rfl
  rw [hz] at S S'
  obtain ⟨-, e2, -, e4⟩ := S
  obtain ⟨-, e2', -, e4'⟩ := S'
  have h11 := phi1i_mul m hp t1 hR.r1
  have h12 := phi1i_mul m hp t2 hR.r2
  obtain ⟨hφ1, hφ2⟩ := phi_signs m hδ hσ hp t1 t2 hR
  simp only [piStat_sw] at e2' e4'
  simp only [sw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e2' e4'
  simp only [hz, mul_zero, Real.exp_zero, one_mul] at e2 e2'
  have hX1 : (phi1i m t1 - phi1i m t2) * (B1f m t1 t2 0 + B1f (swP m) t1 t2 0 * phi1i (swP m) t1)
      = 0 := by
    linear_combination e4 + B1f (swP m) t1 t2 0 * h11 + B2f (swP m) t1 t2 0 * h12 - e2'
      + phi1i m t2 * e2 - phi1i m t2 * e4'
  have hX1' : B1f m t1 t2 0 + B1f (swP m) t1 t2 0 * phi1i (swP m) t1 = 0 :=
    (mul_eq_zero.1 hX1).resolve_left (sub_ne_zero.2 (by intro h; linarith))
  have hX2 : B2f m t1 t2 0 + B2f (swP m) t1 t2 0 * phi1i (swP m) t2 = 0 := by
    linear_combination -e2 + e4' - hX1'
  have hcc : c / c = 1 := div_self hc.ne'
  fin_cases j
  · simp only [fm, hz, hcc, Real.one_rpow, sub_self, mul_zero, zero_add, sw,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta]
    linear_combination (-t1 * c / (1 + t1)) * hX1' + (-t2 * c / (1 + t2)) * hX2
  · simp only [fm, hz, hcc, Real.one_rpow, sub_self, mul_zero, zero_add, sw,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
    linear_combination (t1 * c / (1 + t1) * phi1i m t1) * hX1'
      - (t1 * c / (1 + t1) * B1f (swP m) t1 t2 0) * h11
      + (t2 * c / (1 + t2) * phi1i m t2) * hX2 - (t2 * c / (1 + t2) * B2f (swP m) t1 t2 0) * h12

lemma fm_cont (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (t1 t2 : ℝ) (hR : Roots m t1 t2) (j : Fin 2) :
    ContinuousOn (fun a : Fin 2 → ℝ => fm m t1 t2 (a 0) (a 1) j)
      {a | (∀ k, 0 < a k) ∧ a 0 ≤ a 1} := by
  set S : Set (Fin 2 → ℝ) := {a | (∀ k, 0 < a k) ∧ a 0 ≤ a 1}
  have hc0 : ContinuousOn (fun a : Fin 2 → ℝ => a 0) S := (continuous_apply 0).continuousOn
  have hc1 : ContinuousOn (fun a : Fin 2 → ℝ => a 1) S := (continuous_apply 1).continuousOn
  have hl0 : ContinuousOn (fun a : Fin 2 → ℝ => Real.log (a 0)) S :=
    hc0.log (fun a ha => (ha.1 0).ne')
  have hl1 : ContinuousOn (fun a : Fin 2 → ℝ => Real.log (a 1)) S :=
    hc1.log (fun a ha => (ha.1 1).ne')
  have hd : ContinuousOn (fun a : Fin 2 → ℝ => Real.log (a 1) - Real.log (a 0)) S := hl1.sub hl0
  have hK : Continuous (Kf m t1 t2) := by unfold Kf; fun_prop
  have hA : ContinuousOn (fun a : Fin 2 → ℝ => Af m t1 t2 (Real.log (a 1) - Real.log (a 0))) S := by
    unfold Af
    exact continuousOn_const.div (hK.comp_continuousOn hd) (fun a ha =>
      (Kf_neg m hδ hσ hp t1 t2 hR _ (sub_nonneg.2 (Real.log_le_log (ha.1 0) ha.2))).ne)
  have hE : ∀ r : ℝ, ContinuousOn
      (fun a : Fin 2 → ℝ => Real.exp (r * (Real.log (a 1) - Real.log (a 0)))) S :=
    fun r => Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hd)
  have hB1 : ContinuousOn
      (fun a : Fin 2 → ℝ => B1f m t1 t2 (Real.log (a 1) - Real.log (a 0))) S := by
    unfold B1f
    exact ((continuousOn_const.mul ((((hE _).sub (hE _)).mul hA).sub continuousOn_const)).sub
      (((continuousOn_const.mul (hE _)).sub (continuousOn_const.mul (hE _))).mul hA)).div_const _
  have hB2 : ContinuousOn
      (fun a : Fin 2 → ℝ => B2f m t1 t2 (Real.log (a 1) - Real.log (a 0))) S := by
    unfold B2f
    exact ((((continuousOn_const.mul (hE _)).sub (continuousOn_const.mul (hE _))).mul hA).sub
      (continuousOn_const.mul ((((hE _).sub (hE _)).mul hA).sub continuousOn_const))).div_const _
  have hq : ContinuousOn (fun a : Fin 2 → ℝ => a 1 / a 0) S := hc1.div hc0 (fun a ha => (ha.1 0).ne')
  have hrp : ∀ r : ℝ, ContinuousOn (fun a : Fin 2 → ℝ => (a 1 / a 0) ^ r) S :=
    fun r => hq.rpow_const (fun a ha => Or.inl (div_pos (ha.1 1) (ha.1 0)).ne')
  fin_cases j
  · simp only [fm, Matrix.cons_val_zero, Fin.zero_eta]
    exact ((((((hA.mul continuousOn_const).mul hc0).div_const _).mul
      ((hrp _).sub continuousOn_const)).add
      ((((hA.neg.mul continuousOn_const).mul hc0).div_const _).mul
      ((hrp _).sub continuousOn_const))).sub
      (((hB1.mul continuousOn_const).mul hc1).div_const _)).sub
      (((hB2.mul continuousOn_const).mul hc1).div_const _)
  · simp only [fm, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
    exact ((((hB1.mul continuousOn_const).mul continuousOn_const).div_const _).add
      (((hB2.mul continuousOn_const).mul continuousOn_const).div_const _)).mul hc1

end MFIrrevFam

open MFIrrev.Equilibrium MFIrrevFam in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0) :
    ∃ G : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ,
      (∀ a : Fin 2 → ℝ, (∀ j, 0 < a j) →
        (∀ j, Monotone fun z => G a z j) ∧
        (∀ j, ∀ z, z < Real.log (a j) → G a z j = 0) ∧
        (∀ j, Continuous fun z => G a z j) ∧
        (∀ j, ContDiffOn ℝ 1 (fun z => G a z j) {Real.log (a j)}ᶜ) ∧
        (∀ j, ContDiffOn ℝ 2 (fun z => G a z j) {Real.log (a 0), Real.log (a 1)}ᶜ) ∧
        (∀ j, ∀ z, Real.log (a j) < z → z ≠ Real.log (a 0) → z ≠ Real.log (a 1) →
          m.σ j ^ 2 / 2 * deriv (deriv fun y => G a y j) z
            + (m.δ + m.σ j ^ 2 / 2) * deriv (fun y => G a y j) z
            + ∑ k, genMat m k j * G a z k = 0) ∧
        (∀ j, Tendsto (fun z => G a z j) atTop (𝓝 (piStat m j))) ∧
        (∀ j, IntegrableOn (fun y => piStat m j - G a (Real.log y) j) (Ioi 0))) ∧
      ∀ j : Fin 2, ContinuousOn (fun a => ∫ y in Ioi 0, (piStat m j - G a (Real.log y) j))
        {a : Fin 2 → ℝ | ∀ k, 0 < a k} := by
  classical
  obtain ⟨t1, t2, hR, hR'⟩ := roots_both m hδ hσ hp hθ
  have hσ' : ∀ j, 0 < (swP m).σ j := fun j => hσ (sw j)
  have hp' : ∀ j, 0 < (swP m).p j ∧ (swP m).p j < 1 := fun j => hp (sw j)
  let G : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun a =>
    if a 0 ≤ a 1 then Pio m t1 t2 (a 0) (a 1)
    else fun z j => Pio (swP m) t1 t2 (a 1) (a 0) z (sw j)
  have key : ∀ a : Fin 2 → ℝ, (∀ j, 0 < a j) →
      Sol m (fun j => Real.log (a j)) (G a) ∧
      ∀ j, IntegrableOn (fun y => piStat m j - G a (Real.log y) j) (Ioi 0) ∧
        ∫ y in Ioi 0, (piStat m j - G a (Real.log y) j) =
          if a 0 ≤ a 1 then fm m t1 t2 (a 0) (a 1) j
          else fm (swP m) t1 t2 (a 1) (a 0) (sw j) := by
    intro a ha
    by_cases h : a 0 ≤ a 1
    · obtain ⟨hS, hI⟩ := ordered m hδ hσ hp t1 t2 hR (a 0) (a 1) (ha 0) h
      have hb : (fun j => Real.log (a j)) = ![Real.log (a 0), Real.log (a 1)] := by
        funext j; fin_cases j <;> rfl
      simp only [G, if_pos h]
      rw [hb]; exact ⟨hS, hI⟩
    · have h' : a 1 ≤ a 0 := le_of_lt (not_le.mp h)
      obtain ⟨hS, hI⟩ := ordered (swP m) hδ hσ' hp' t1 t2 hR' (a 1) (a 0) (ha 1) h'
      have hS2 := Sol_sw m _ _ hS
      have hb : (fun j => ![Real.log (a 1), Real.log (a 0)] (sw j)) = fun j => Real.log (a j) := by
        funext j; fin_cases j <;> rfl
      simp only [G, if_neg h]
      rw [hb] at hS2
      refine ⟨hS2, fun j => ?_⟩
      have hπ : piStat m j = piStat (swP m) (sw j) := by rw [piStat_sw, sw_sw]
      rw [hπ]; exact hI (sw j)
  refine ⟨G, fun a ha => ?_, fun j => ?_⟩
  · obtain ⟨⟨mo, ze, co, c1, c2, od, li⟩, hI⟩ := key a ha
    exact ⟨mo, ze, co, c1, c2, od, li, fun j => (hI j).1⟩
  · have heq : EqOn (fun a => ∫ y in Ioi 0, (piStat m j - G a (Real.log y) j))
        (fun a => if a 0 ≤ a 1 then fm m t1 t2 (a 0) (a 1) j
          else fm (swP m) t1 t2 (a 1) (a 0) (sw j)) {a | ∀ k, 0 < a k} :=
      fun a ha => ((key a ha).2 j).2
    refine ContinuousOn.congr ?_ heq
    have hcl : IsClosed {a : Fin 2 → ℝ | a 0 ≤ a 1} :=
      isClosed_le (continuous_apply 0) (continuous_apply 1)
    have hcl' : closure {a : Fin 2 → ℝ | ¬ a 0 ≤ a 1} ⊆ {a | a 1 ≤ a 0} :=
      closure_minimal (fun a ha => le_of_lt (not_le.mp ha))
        (isClosed_le (continuous_apply 1) (continuous_apply 0))
    apply ContinuousOn.if
    · intro a ⟨ha, hfr⟩
      have h1 : a 0 ≤ a 1 := hcl.frontier_subset hfr
      have h2 : a 1 ≤ a 0 := by
        rw [← frontier_compl] at hfr
        exact hcl' (frontier_subset_closure hfr)
      have he : a 1 = a 0 := le_antisymm h2 h1
      rw [he]
      exact diag m hδ hσ hp t1 t2 hR hR' (a 0) (ha 0) j
    · refine (fm_cont m hδ hσ hp t1 t2 hR j).mono ?_
      rintro a ⟨ha, hc⟩
      rw [hcl.closure_eq] at hc
      exact ⟨ha, hc⟩
    · have hsw : Continuous (fun a : Fin 2 → ℝ => fun i => a (sw i)) :=
        continuous_pi (fun i => continuous_apply (sw i))
      have hmaps : MapsTo (fun a : Fin 2 → ℝ => fun i => a (sw i))
          ({a : Fin 2 → ℝ | ∀ k, 0 < a k} ∩ closure {a | ¬ a 0 ≤ a 1})
          {b : Fin 2 → ℝ | (∀ k, 0 < b k) ∧ b 0 ≤ b 1} := by
        rintro a ⟨ha, hc⟩
        refine ⟨fun k => ha (sw k), ?_⟩
        have := hcl' hc
        simp only [mem_setOf_eq] at this
        simp only [sw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact this
      have hc := (fm_cont (swP m) hδ hσ' hp' t1 t2 hR' (sw j)).comp hsw.continuousOn hmaps
      refine hc.congr (fun a _ => ?_)
      simp only [Function.comp, sw, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
