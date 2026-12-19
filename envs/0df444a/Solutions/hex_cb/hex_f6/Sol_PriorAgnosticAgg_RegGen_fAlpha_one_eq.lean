-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_fAlpha_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:47:08.480603+00:00
-- url     : https://prove2.me/submissions/72ed8a8d-ea2f-4b95-a394-a4084f65ebb8

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1
import Theorems.hex_0b.hex_e3.Thm_PriorAgnosticAgg_corollary_4_2
import Theorems.hex_96.hex_61.Thm_PriorAgnosticAgg_fAlpha_admissible

universe u
namespace PriorAgnosticAgg
open MeasureTheory Set

namespace Instance
variable (I : Instance.{u})

lemma theta_mem (p : Bool × I.S₁ × I.S₂) : I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  unfold theta stateVal; split_ifs <;> constructor <;> linarith

lemma measurable_theta : Measurable I.theta := by
  unfold theta stateVal
  exact (Measurable.of_discrete (f := fun b : Bool => if b then I.θ₂ else I.θ₁)).comp measurable_fst

lemma integrable_theta : Integrable I.theta I.law :=
  Integrable.of_bound I.measurable_theta.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      have := I.theta_mem p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

lemma sigma₁_le : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_fst.comp measurable_snd).comap_le
lemma sigma₂_le : I.sigma₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_snd.comp measurable_snd).comap_le
lemma sigma₁₂_le : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  measurable_snd.comap_le
lemma sigma₁_le_sigma₁₂ : I.sigma₁ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.1) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le
lemma sigma₂_le_sigma₁₂ : I.sigma₂ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.2) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

/-- conditional expectations of `θ` lie in `[0,1]` a.e. -/
lemma condExp_theta_mem (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    ∀ᵐ p ∂I.law, condExp m I.law I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law I.theta :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (I.theta_mem p).1)
  have h1 : condExp m I.law I.theta ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono I.integrable_theta (integrable_const _)
      (Filter.Eventually.of_forall fun p => (I.theta_mem p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩


/-- conditional expectations of `[0,1]`-valued measurable functions lie in `[0,1]` a.e. -/
lemma condExp_mem_Icc (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (g : Bool × I.S₁ × I.S₂ → ℝ)
    (hgm : @Measurable _ _ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) _ g) (hg : ∀ p, g p ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂I.law, condExp m I.law g p ∈ Icc (0:ℝ) 1 := by
  have hgi : Integrable g I.law := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hg p).1, (hg p).2])
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law g :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (hg p).1)
  have h1 : condExp m I.law g ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono hgi (integrable_const _) (Filter.Eventually.of_forall fun p => (hg p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩

/-- the event `θ = θ₂` -/
def highSet : Set (Bool × I.S₁ × I.S₂) := {p | p.1 = true}

lemma measurableSet_highSet : MeasurableSet I.highSet :=
  measurable_fst (measurableSet_singleton true)

lemma highInd_eq : I.highInd = I.highSet.indicator 1 := by
  funext p; unfold highInd highSet; by_cases h : p.1 = true <;> simp [h]

lemma measurable_highInd : Measurable I.highInd := by
  rw [highInd_eq]; exact measurable_one.indicator I.measurableSet_highSet

lemma highInd_mem (p : Bool × I.S₁ × I.S₂) : I.highInd p ∈ Icc (0:ℝ) 1 := by
  unfold highInd; split_ifs <;> norm_num

lemma integrable_highInd : Integrable I.highInd I.law :=
  Integrable.of_bound I.measurable_highInd.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(I.highInd_mem p).1, (I.highInd_mem p).2])


lemma theta_eq : I.theta = fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p := by
  funext p; unfold theta stateVal highInd; split_ifs <;> ring

lemma condExp_theta (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    condExp m I.law I.theta =ᵐ[I.law]
      fun p => I.θ₁ + (I.θ₂ - I.θ₁) * condExp m I.law I.highInd p := by
  rw [theta_eq]
  have e1 := condExp_add (m := m) (μ := I.law) (integrable_const I.θ₁)
    (I.integrable_highInd.const_mul (I.θ₂ - I.θ₁))
  have e2 := condExp_smul (m := m) (μ := I.law) (I.θ₂ - I.θ₁) I.highInd
  rw [condExp_const hm] at e1
  filter_upwards [e1, e2] with p hp1 hp2
  have : (fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p)
      = (fun _ => I.θ₁) + (fun p => (I.θ₂ - I.θ₁) * I.highInd p) := rfl
  rw [this, hp1]
  have : (fun p => (I.θ₂ - I.θ₁) * I.highInd p) = (I.θ₂ - I.θ₁) • I.highInd := rfl
  simp only [Pi.add_apply, this, hp2, Pi.smul_apply, smul_eq_mul]


lemma bdd_of_mem {f : Bool × I.S₁ × I.S₂ → ℝ} (h : ∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂I.law, ‖f p‖ ≤ 1 := by
  filter_upwards [h] with p hp
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp.1, hp.2]

lemma int_of_mem {f : Bool × I.S₁ × I.S₂ → ℝ} (hf : AEStronglyMeasurable f I.law)
    (h : ∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) : Integrable f I.law :=
  Integrable.of_bound hf 1 (I.bdd_of_mem h)

/-- pulling a bounded `m`-measurable factor out of `E[θ | m]` under the integral -/
lemma int_mul_condExp (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (h : Bool × I.S₁ × I.S₂ → ℝ) (hh : StronglyMeasurable[m] h)
    (hb : ∀ᵐ p ∂I.law, h p ∈ Icc (0:ℝ) 1) :
    ∫ p, h p * condExp m I.law I.theta p ∂I.law = ∫ p, h p * I.theta p ∂I.law := by
  have e := condExp_stronglyMeasurable_mul_of_bound hm hh I.integrable_theta 1 (I.bdd_of_mem hb)
  calc ∫ p, h p * condExp m I.law I.theta p ∂I.law
      = ∫ p, condExp m I.law (h * I.theta) p ∂I.law := integral_congr_ae e.symm
    _ = ∫ p, (h * I.theta) p ∂I.law := integral_condExp hm
    _ = ∫ p, h p * I.theta p ∂I.law := rfl

lemma condExp_sm (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    StronglyMeasurable[I.sigma₁₂] (condExp m I.law I.theta) :=
  stronglyMeasurable_condExp.mono hm

/-- `E[(E[θ|m] − E[θ|s])²] = E[E[θ|s]²] − E[E[θ|m]²]` for `m ⊆ σ(s₁,s₂)`. -/
lemma int_sq_diff (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    ∫ p, (condExp m I.law I.theta p - I.bayes p) ^ 2 ∂I.law =
      ∫ p, I.bayes p ^ 2 ∂I.law - ∫ p, condExp m I.law I.theta p ^ 2 ∂I.law := by
  have hm0 := hm.trans I.sigma₁₂_le
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  set r := condExp m I.law I.theta with hr
  set b := I.bayes with hbdef
  have hrm : ∀ᵐ p ∂I.law, r p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem m hm0
  have hbm : ∀ᵐ p ∂I.law, b p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  have rsm : StronglyMeasurable[I.sigma₁₂] r := I.condExp_sm m hm
  have rsm' : StronglyMeasurable[m] r := stronglyMeasurable_condExp
  have bsm : StronglyMeasurable[I.sigma₁₂] b := stronglyMeasurable_condExp
  have rae : AEStronglyMeasurable r I.law := (rsm.mono I.sigma₁₂_le).aestronglyMeasurable
  have bae : AEStronglyMeasurable b I.law := (bsm.mono I.sigma₁₂_le).aestronglyMeasurable
  have prod_mem : ∀ {f g : Bool × I.S₁ × I.S₂ → ℝ}, (∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) →
      (∀ᵐ p ∂I.law, g p ∈ Icc (0:ℝ) 1) → ∀ᵐ p ∂I.law, f p * g p ∈ Icc (0:ℝ) 1 := by
    intro f g hf hg
    filter_upwards [hf, hg] with p h1 h2
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  have irr : Integrable (fun p => r p * r p) I.law := I.int_of_mem (rae.mul rae) (prod_mem hrm hrm)
  have irb : Integrable (fun p => r p * b p) I.law := I.int_of_mem (rae.mul bae) (prod_mem hrm hbm)
  have ibb : Integrable (fun p => b p * b p) I.law := I.int_of_mem (bae.mul bae) (prod_mem hbm hbm)
  -- ∫ r b = ∫ r θ = ∫ r r
  have e1 : ∫ p, r p * b p ∂I.law = ∫ p, r p * I.theta p ∂I.law :=
    I.int_mul_condExp _ I.sigma₁₂_le r rsm hrm
  have e2 : ∫ p, r p * r p ∂I.law = ∫ p, r p * I.theta p ∂I.law :=
    I.int_mul_condExp m hm0 r rsm' hrm
  have hsq : ∀ p, (r p - b p) ^ 2 = (b p * b p - r p * r p) + 2 * (r p * r p - r p * b p) := by
    intro p; ring
  simp_rw [hsq]
  have i0 : ∫ p, (b p * b p - r p * r p + 2 * (r p * r p - r p * b p)) ∂I.law
      = ∫ p, (b p * b p - r p * r p) ∂I.law + ∫ p, 2 * (r p * r p - r p * b p) ∂I.law :=
    integral_add (ibb.sub irr) ((irr.sub irb).const_mul 2)
  have i1 : ∫ p, (b p * b p - r p * r p) ∂I.law = ∫ p, b p * b p ∂I.law - ∫ p, r p * r p ∂I.law :=
    integral_sub ibb irr
  have i2 : ∫ p, 2 * (r p * r p - r p * b p) ∂I.law
      = 2 * (∫ p, r p * r p ∂I.law - ∫ p, r p * b p ∂I.law) := by
    rw [integral_const_mul]; congr 1; exact integral_sub irr irb
  rw [i0, i1, i2, e1, ← e2]
  simp only [sq]; ring

lemma bayes_eq_of_hi (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (h : condExp I.sigma₁₂ I.law I.highInd =ᵐ[I.law] condExp m I.law I.highInd) :
    I.bayes =ᵐ[I.law] condExp m I.law I.theta := by
  filter_upwards [I.condExp_theta _ I.sigma₁₂_le, I.condExp_theta m hm, h] with p h1 h2 h3
  unfold bayes; rw [h1, h2, h3]

lemma measurable_report₁ : Measurable I.report₁ :=
  (stronglyMeasurable_condExp.mono I.sigma₁_le).measurable
lemma measurable_report₂ : Measurable I.report₂ :=
  (stronglyMeasurable_condExp.mono I.sigma₂_le).measurable



/-- pulling a bounded `m`-measurable factor out of `E[θ | m]` under the integral -/
lemma int_mul_condExp' (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (h : Bool × I.S₁ × I.S₂ → ℝ) (hh : StronglyMeasurable[m] h)
    (hb : ∀ᵐ p ∂I.law, ‖h p‖ ≤ 1) :
    ∫ p, h p * condExp m I.law I.theta p ∂I.law = ∫ p, h p * I.theta p ∂I.law := by
  have e := condExp_stronglyMeasurable_mul_of_bound hm hh I.integrable_theta 1 hb
  calc ∫ p, h p * condExp m I.law I.theta p ∂I.law
      = ∫ p, condExp m I.law (h * I.theta) p ∂I.law := integral_congr_ae e.symm
    _ = ∫ p, (h * I.theta) p ∂I.law := integral_condExp hm
    _ = ∫ p, h p * I.theta p ∂I.law := rfl

end Instance



namespace One
open Set

/-- the unbounded multiplier part `q/x + (1-q)/(1-x)` -/
noncomputable def B (x q : ℝ) : ℝ := q / x + (1 - q) / (1 - x)

section Gen
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma iSup_min_mul (a b : ℝ) (hb : 0 ≤ b) :
    ⨆ n : ℕ, ENNReal.ofReal (min a n * b) = ENNReal.ofReal (a * b) := by
  apply le_antisymm
  · exact iSup_le fun n =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hb)
  · refine le_iSup_of_le ⌈a⌉₊ ?_
    rw [min_eq_left (Nat.le_ceil a)]

lemma int_mul_condExp_gen (m : MeasurableSpace Ω) (hm : m ≤ mΩ) {g : Ω → ℝ} (hg : Integrable g μ)
    (h : Ω → ℝ) (hh : StronglyMeasurable[m] h) (C : ℝ) (hb : ∀ᵐ p ∂μ, ‖h p‖ ≤ C) :
    ∫ p, h p * μ[g|m] p ∂μ = ∫ p, h p * g p ∂μ := by
  have e := condExp_stronglyMeasurable_mul_of_bound hm hh hg C hb
  calc ∫ p, h p * μ[g|m] p ∂μ = ∫ p, μ[h * g|m] p ∂μ := integral_congr_ae e.symm
    _ = ∫ p, (h * g) p ∂μ := integral_condExp hm
    _ = _ := rfl

/-- `E[q/x] ≤ 1` for the forecasts `x = E[g|m]`, `q = E[g|m']`, `m ⊆ m'`, `g ≥ 0`. -/
lemma key (m m' : MeasurableSpace Ω) (hm : m ≤ m') (hm' : m' ≤ mΩ) {g : Ω → ℝ}
    (hg : Integrable g μ) (hg0 : ∀ᵐ p ∂μ, 0 ≤ g p) :
    ∫⁻ p, ENNReal.ofReal (μ[g|m'] p / μ[g|m] p) ∂μ ≤ 1 := by
  letI : MeasurableSpace Ω := mΩ
  have hm0 : m ≤ mΩ := hm.trans hm'
  have hx0 : ∀ᵐ p ∂μ, 0 ≤ μ[g|m] p := condExp_nonneg hg0
  have hq0 : ∀ᵐ p ∂μ, 0 ≤ μ[g|m'] p := condExp_nonneg hg0
  have xsm : StronglyMeasurable[m] (μ[g|m]) := stronglyMeasurable_condExp
  have qsm : StronglyMeasurable[m'] (μ[g|m']) := stronglyMeasurable_condExp
  set x := μ[g|m] with hx
  set q := μ[g|m'] with hq
  let h : ℕ → Ω → ℝ := fun n p => min (x p)⁻¹ n
  have hsm : ∀ n, StronglyMeasurable[m] (h n) := fun n =>
    (xsm.measurable.inv.min measurable_const).stronglyMeasurable
  have hnn : ∀ n, ∀ᵐ p ∂μ, 0 ≤ h n p := fun n => by
    filter_upwards [hx0] with p hp
    exact le_min (inv_nonneg.2 hp) n.cast_nonneg
  have hb : ∀ n, ∀ᵐ p ∂μ, ‖h n p‖ ≤ n := fun n => by
    filter_upwards [hnn n] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp]; exact min_le_right _ _
  have hint : ∀ n, ∫ p, h n p * q p ∂μ ≤ 1 := fun n => by
    rw [hq, int_mul_condExp_gen m' hm' hg (h n) ((hsm n).mono hm) n (hb n),
      ← int_mul_condExp_gen m hm0 hg (h n) (hsm n) n (hb n), ← hx]
    calc ∫ p, h n p * x p ∂μ ≤ ∫ _p, (1:ℝ) ∂μ := by
          refine integral_mono_ae ?_ (integrable_const _) ?_
          · exact integrable_condExp.bdd_mul ((hsm n).mono hm0).aestronglyMeasurable (hb n)
          · filter_upwards [hx0] with p hp
            rcases hp.eq_or_lt with h0 | hpos
            · rw [← h0]; simp
            · calc h n p * x p ≤ (x p)⁻¹ * x p :=
                    mul_le_mul_of_nonneg_right (min_le_left _ _) hp
                _ = 1 := inv_mul_cancel₀ hpos.ne'
      _ = 1 := by simp
  let F : ℕ → Ω → ENNReal := fun n p => ENNReal.ofReal (h n p * max (q p) 0)
  have Fmeas : ∀ n, Measurable (F n) := fun n =>
    ((((hsm n).mono hm0).measurable).mul
      (((qsm.mono hm').measurable).max measurable_const)).ennreal_ofReal
  have Fmono : Monotone F := fun n k hnk p =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (Nat.cast_le.2 hnk)) (le_max_right _ _))
  calc ∫⁻ p, ENNReal.ofReal (q p / x p) ∂μ = ∫⁻ p, ⨆ n, F n p ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hq0] with p hp
        simp only [F, h]
        rw [iSup_min_mul _ _ (le_max_right _ _), max_eq_left hp, div_eq_inv_mul]
    _ = ⨆ n, ∫⁻ p, F n p ∂μ := lintegral_iSup Fmeas Fmono
    _ ≤ 1 := by
        refine iSup_le fun n => ?_
        have i1 : Integrable (fun p => h n p * q p) μ :=
          integrable_condExp.bdd_mul ((hsm n).mono hm0).aestronglyMeasurable (hb n)
        have e : ∫⁻ p, F n p ∂μ = ∫⁻ p, ENNReal.ofReal (h n p * q p) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hq0] with p hp
          simp only [F]; rw [max_eq_left hp]
        rw [e, ← ofReal_integral_eq_lintegral_ofReal i1
          (by filter_upwards [hnn n, hq0] with p h1 h2; exact mul_nonneg h1 h2)]
        exact ENNReal.ofReal_le_one.2 (hint n)

/-- `x = E[g|m] = 0` forces `q = E[g|m'] = 0` almost surely. -/
lemma zero_of_zero (m m' : MeasurableSpace Ω) (hm : m ≤ m') (hm' : m' ≤ mΩ) {g : Ω → ℝ}
    (hg : Integrable g μ) (hg0 : ∀ᵐ p ∂μ, 0 ≤ g p) :
    ∀ᵐ p ∂μ, μ[g|m] p = 0 → μ[g|m'] p = 0 := by
  letI : MeasurableSpace Ω := mΩ
  have hm0 := hm.trans hm'
  set S := {p | μ[g|m] p = 0} with hSdef
  have hS : MeasurableSet[m] S :=
    (stronglyMeasurable_condExp (m := m) (μ := μ) (f := g)).measurable (measurableSet_singleton 0)
  have hS0 : MeasurableSet S := hm0 _ hS
  have e1 : ∫ p in S, μ[g|m'] p ∂μ = ∫ p in S, g p ∂μ := setIntegral_condExp hm' hg (hm _ hS)
  have e2 : ∫ p in S, μ[g|m] p ∂μ = ∫ p in S, g p ∂μ := setIntegral_condExp hm0 hg hS
  have e3 : ∫ p in S, μ[g|m] p ∂μ = 0 := by
    rw [setIntegral_congr_fun hS0 (g := fun _ => (0:ℝ)) (fun p hp => hp)]; simp
  have hz : ∫ p in S, μ[g|m'] p ∂μ = 0 := by rw [e1, ← e2, e3]
  have hnn : 0 ≤ᵐ[μ.restrict S] μ[g|m'] := ae_restrict_of_ae (condExp_nonneg hg0)
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn integrable_condExp.integrableOn).1 hz
  rw [Filter.EventuallyEq, ae_restrict_iff' hS0] at h2
  filter_upwards [h2] with p hp h0 using hp h0

end Gen

lemma measurable_B : Measurable (fun z : ℝ × ℝ => B z.1 z.2) := by
  unfold B; fun_prop

/-- per-expert facts: integrability of the multiplier, its mean, and correctness at extreme reports -/
lemma expert (I : Instance.{u}) (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    Integrable (fun p => B (condExp m I.law I.theta p) (I.bayes p)) I.law ∧
    ∫ p, B (condExp m I.law I.theta p) (I.bayes p) ∂I.law ≤ 2 ∧
    (∀ᵐ p ∂I.law, condExp m I.law I.theta p = 0 → I.bayes p = 0) ∧
    (∀ᵐ p ∂I.law, condExp m I.law I.theta p = 1 → I.bayes p = 1) := by
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  have hm0 : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    hm.trans I.sigma₁₂_le
  have hθ0 : ∀ᵐ p ∂I.law, 0 ≤ I.theta p := ae_of_all _ fun p => (I.theta_mem p).1
  have i1 : Integrable (fun p => 1 - I.theta p) I.law :=
    (integrable_const _).sub I.integrable_theta
  have h1θ0 : ∀ᵐ p ∂I.law, 0 ≤ 1 - I.theta p :=
    ae_of_all _ fun p => sub_nonneg.2 (I.theta_mem p).2
  have flip : ∀ (m₁ : MeasurableSpace (Bool × I.S₁ × I.S₂)),
      m₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) →
      condExp m₁ I.law (fun p => 1 - I.theta p) =ᵐ[I.law] fun p => 1 - condExp m₁ I.law I.theta p := by
    intro m₁ hm₁
    have e := condExp_sub (m := m₁) (integrable_const (1:ℝ)) I.integrable_theta
    rw [condExp_const hm₁] at e
    exact e
  have fx := flip m hm0
  have fq := flip I.sigma₁₂ I.sigma₁₂_le
  have xm := I.condExp_theta_mem m hm0
  have qm := I.condExp_theta_mem _ I.sigma₁₂_le
  have KA := key m I.sigma₁₂ hm I.sigma₁₂_le I.integrable_theta hθ0
  have KB : ∫⁻ p, ENNReal.ofReal ((1 - I.bayes p) / (1 - condExp m I.law I.theta p)) ∂I.law ≤ 1 := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (key m I.sigma₁₂ hm I.sigma₁₂_le i1 h1θ0)
    filter_upwards [fx, fq] with p h1 h2
    rw [h1, h2]; rfl
  have ZA := zero_of_zero m I.sigma₁₂ hm I.sigma₁₂_le I.integrable_theta hθ0
  have ZB := zero_of_zero m I.sigma₁₂ hm I.sigma₁₂_le i1 h1θ0
  have xsm : Measurable (condExp m I.law I.theta) :=
    (stronglyMeasurable_condExp.mono hm0).measurable
  have qsm : Measurable I.bayes := (stronglyMeasurable_condExp.mono I.sigma₁₂_le).measurable
  have Bm : Measurable (fun p => B (condExp m I.law I.theta p) (I.bayes p)) :=
    measurable_B.comp (xsm.prodMk qsm)
  have Bnn : 0 ≤ᵐ[I.law] fun p => B (condExp m I.law I.theta p) (I.bayes p) := by
    filter_upwards [xm, qm] with p h1 h2
    have h2' : I.bayes p ∈ Set.Icc (0:ℝ) 1 := h2
    unfold B
    exact add_nonneg (div_nonneg h2'.1 h1.1) (div_nonneg (by linarith [h2'.2]) (by linarith [h1.2]))
  have L : ∫⁻ p, ENNReal.ofReal (B (condExp m I.law I.theta p) (I.bayes p)) ∂I.law ≤ 2 := by
    calc ∫⁻ p, ENNReal.ofReal (B (condExp m I.law I.theta p) (I.bayes p)) ∂I.law
        ≤ ∫⁻ p, (ENNReal.ofReal (I.bayes p / condExp m I.law I.theta p)
            + ENNReal.ofReal ((1 - I.bayes p) / (1 - condExp m I.law I.theta p))) ∂I.law :=
          lintegral_mono fun p => ENNReal.ofReal_add_le
      _ = ∫⁻ p, ENNReal.ofReal (I.bayes p / condExp m I.law I.theta p) ∂I.law
            + ∫⁻ p, ENNReal.ofReal ((1 - I.bayes p) / (1 - condExp m I.law I.theta p)) ∂I.law :=
          lintegral_add_left ((qsm.div xsm).ennreal_ofReal) _
      _ ≤ 1 + 1 := add_le_add KA KB
      _ = 2 := by norm_num
  have Bint : Integrable (fun p => B (condExp m I.law I.theta p) (I.bayes p)) I.law :=
    (lintegral_ofReal_ne_top_iff_integrable Bm.aestronglyMeasurable Bnn).1
      (ne_top_of_le_ne_top (by norm_num) L)
  refine ⟨Bint, ?_, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae Bnn Bm.aestronglyMeasurable]
    have : (2 : ENNReal).toReal = 2 := by norm_num
    rw [← this]
    exact ENNReal.toReal_mono (by norm_num) L
  · exact ZA
  · filter_upwards [ZB, fx, fq] with p h h1 h2 hx
    rw [h1, h2] at h
    have := h (by simp [hx])
    change condExp I.sigma₁₂ I.law I.theta p = 1
    linarith


/-- the bounded multiplier `φ(x) = 25(1-2x)/(72 - 168x + 168x²)` -/
noncomputable def phi (x : ℝ) : ℝ := 25 * (1 - 2 * x) / (168 * (x - 1 / 2) ^ 2 + 30)

lemma phi_den {x : ℝ} : 0 < 168 * (x - 1 / 2) ^ 2 + 30 := by positivity

lemma phi_abs {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |phi x| ≤ 1 := by
  have hd : 0 < 168 * (x - 1 / 2) ^ 2 + 30 := phi_den
  unfold phi; rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  constructor <;> nlinarith [hx.1, hx.2]

lemma phi_mul_le {x : ℝ} : phi x * x ≤ 1 / 6 := by
  have hd : 0 < 168 * (x - 1 / 2) ^ 2 + 30 := phi_den
  unfold phi; rw [div_mul_eq_mul_div, div_le_iff₀ hd]; nlinarith [sq_nonneg (x - 1/3)]

lemma phi_mul_ge {x : ℝ} : -(1 / 6) ≤ phi x * (1 - x) := by
  have hd : 0 < 168 * (x - 1 / 2) ^ 2 + 30 := phi_den
  unfold phi; rw [div_mul_eq_mul_div, le_div_iff₀ hd]; nlinarith [sq_nonneg (x - 2/3)]

lemma measurable_phi : Measurable phi := by
  unfold phi; fun_prop

/-- the certificate numerator in the coordinates `t = PS`, `d = (P - S)²` -/
noncomputable def NA (t d : ℝ) : ℝ := ((1:ℝ)/3) * t ^ 9 * d ^ 0 + ((1:ℝ)/6) * t ^ 8 * d ^ 1 + ((-7:ℝ)/9) * t ^ 8 * d ^ 0 + ((-2:ℝ)/9) * t ^ 7 * d ^ 1 + ((-1:ℝ)/9) * t ^ 7 * d ^ 0 + ((-1:ℝ)/18) * t ^ 6 * d ^ 2 + ((23:ℝ)/18) * t ^ 6 * d ^ 1 + ((26:ℝ)/9) * t ^ 6 * d ^ 0 + (1:ℝ) * t ^ 5 * d ^ 2 + ((-76:ℝ)/9) * t ^ 5 * d ^ 1 + ((-61:ℝ)/9) * t ^ 5 * d ^ 0 + ((1:ℝ)/6) * t ^ 4 * d ^ 3 + ((-19:ℝ)/9) * t ^ 4 * d ^ 2 + ((-13:ℝ)/18) * t ^ 4 * d ^ 1 + ((29:ℝ)/3) * t ^ 4 * d ^ 0 + (2:ℝ) * t ^ 3 * d ^ 2 + ((142:ℝ)/9) * t ^ 3 * d ^ 1 + ((-83:ℝ)/9) * t ^ 3 * d ^ 0 + ((1:ℝ)/3) * t ^ 2 * d ^ 3 + ((71:ℝ)/18) * t ^ 2 * d ^ 2 + ((-59:ℝ)/18) * t ^ 2 * d ^ 1 + ((56:ℝ)/9) * t ^ 2 * d ^ 0 + (1:ℝ) * t ^ 1 * d ^ 2 + (8:ℝ) * t ^ 1 * d ^ 1 + ((-26:ℝ)/9) * t ^ 1 * d ^ 0 + ((1:ℝ)/6) * t ^ 0 * d ^ 3 + (2:ℝ) * t ^ 0 * d ^ 2 + ((-13:ℝ)/9) * t ^ 0 * d ^ 1 + ((2:ℝ)/3) * t ^ 0 * d ^ 0

lemma sosA (t d : ℝ) (ht : 0 ≤ t) (hd : 0 ≤ d) : 0 ≤ NA t d := by
  have e : NA t d =
      ((2:ℝ)/3) * ((1:ℝ) * ((t - 1)^2) + ((-651:ℝ)/1000) * (t*(t - 1)^2) + ((723:ℝ)/2000) * (t^2*(t - 1)^2) + ((-2751:ℝ)/2000) * (d) + ((291:ℝ)/1000) * (d*t) + ((-39:ℝ)/1000) * (d*t^2) + ((-99:ℝ)/2000) * (d*t^3)) ^ 2 +
      ((1348199:ℝ)/1500000) * ((1:ℝ) * (t*(t - 1)^2) + ((-822327:ℝ)/2696398) * (t^2*(t - 1)^2) + ((-137901:ℝ)/2696398) * (d) + ((-568059:ℝ)/1348199) * (d*t) + ((-268389:ℝ)/1348199) * (d*t^2) + ((244551:ℝ)/2696398) * (d*t^3)) ^ 2 +
      ((9304656547:ℝ)/12133791000) * ((1:ℝ) * (t^2*(t - 1)^2) + ((-4787061651:ℝ)/9304656547) * (d) + ((-12804204357:ℝ)/18609313094) * (d*t) + ((-3751385886:ℝ)/9304656547) * (d*t^2) + ((-1482871374:ℝ)/9304656547) * (d*t^3)) ^ 2 +
      ((3076776657161:ℝ)/4652328273500) * ((1:ℝ) * (d) + ((-567463606849:ℝ)/3076776657161) * (d*t) + ((-1107019886885:ℝ)/6153553314322) * (d*t^2) + ((17705253307:ℝ)/6153553314322) * (d*t^3)) ^ 2 +
      ((134566345512387011:ℝ)/110763959657796000) * ((1:ℝ) * (d*t) + ((-40704802168409712:ℝ)/134566345512387011) * (d*t^2) + ((-14929454920540086:ℝ)/134566345512387011) * (d*t^3)) ^ 2 +
      ((690426655044297257651:ℝ)/2422194219222966198000) * ((1:ℝ) * (d*t^2) + ((-353059057921793636367:ℝ)/690426655044297257651) * (d*t^3)) ^ 2 +
      ((7598200837325279011561:ℝ)/3106919947699337659429500) * ((1:ℝ) * (d*t^3)) ^ 2 +
      t * ((1453:ℝ)/2250) * ((1:ℝ) * ((t - 1)^2) + ((-1485:ℝ)/5812) * (t*(t - 1)^2) + ((-36:ℝ)/1453) * (t^2*(t - 1)^2) + ((693:ℝ)/5812) * (d) + ((-1035:ℝ)/2906) * (d*t) + ((99:ℝ)/5812) * (d*t^2)) ^ 2 +
      t * ((50370127:ℝ)/52308000) * ((1:ℝ) * (t*(t - 1)^2) + ((-10204668:ℝ)/50370127) * (t^2*(t - 1)^2) + ((-31297239:ℝ)/50370127) * (d) + ((-323154:ℝ)/606869) * (d*t) + ((3128571:ℝ)/50370127) * (d*t^2)) ^ 2 +
      t * ((11084448991:ℝ)/37777595250) * ((1:ℝ) * (t^2*(t - 1)^2) + ((-536817165:ℝ)/1007677181) * (d) + ((332836557:ℝ)/6333970852) * (d*t) + ((-12036327924:ℝ)/11084448991) * (d*t^2)) ^ 2 +
      t * ((253375779429:ℝ)/251919295250) * ((1:ℝ) * (d) + ((45362140075:ℝ)/506751558858) * (d*t) + ((-53218951343:ℝ)/168917186286) * (d*t^2)) ^ 2 +
      t * ((11819328269796671:ℝ)/11148534294876000) * ((1:ℝ) * (d*t) + ((-6133092271131648:ℝ)/11819328269796671) * (d*t^2)) ^ 2 +
      t * ((9790635901558001:ℝ)/11819328269796671000) * ((1:ℝ) * (d*t^2)) ^ 2 +
      d * ((1753:ℝ)/4500) * ((1:ℝ) * (1) + ((1143:ℝ)/3506) * (t) + ((495:ℝ)/1753) * (t^2) + ((-135:ℝ)/1753) * (t^3) + ((-288:ℝ)/1753) * (t^4) + ((-288:ℝ)/1753) * (d) + ((-72:ℝ)/1753) * (d*t) + ((216:ℝ)/1753) * (d*t^2)) ^ 2 +
      d * ((91658647:ℝ)/31554000) * ((1:ℝ) * (t) + ((36701676:ℝ)/91658647) * (t^2) + ((-30267216:ℝ)/91658647) * (t^3) + ((-7924320:ℝ)/91658647) * (t^4) + ((-3885408:ℝ)/91658647) * (d) + ((9693900:ℝ)/91658647) * (d*t) + ((799938:ℝ)/91658647) * (d*t^2)) ^ 2 +
      d * ((807182107451:ℝ)/412463911500) * ((1:ℝ) * (t^2) + ((-797244078771:ℝ)/1614364214902) * (t^3) + ((-12113790102:ℝ)/807182107451) * (t^4) + ((-2988468585:ℝ)/1614364214902) * (d) + ((50115765420:ℝ)/807182107451) * (d*t) + ((-17201822661:ℝ)/807182107451) * (d*t^2)) ^ 2 +
      d * ((6936945930823909:ℝ)/14529277934118000) * ((1:ℝ) * (t^3) + ((-3608514696823560:ℝ)/6936945930823909) * (t^4) + ((154314846653391:ℝ)/6936945930823909) * (d) + ((-3832540647944472:ℝ)/6936945930823909) * (d*t) + ((1924725309686460:ℝ)/6936945930823909) * (d*t^2)) ^ 2 +
      d * ((4999666728914551:ℝ)/1040541889623586350) * ((1:ℝ) * (t^4) + ((17294561844501285:ℝ)/9999333457829102) * (d) + ((-163678842631903728:ℝ)/24998333644572755) * (d*t) + ((-50142734641163019:ℝ)/24998333644572755) * (d*t^2)) ^ 2 +
      d * ((408920987180830609:ℝ)/2999800037348730600) * ((1:ℝ) * (d) + ((-2806314150725232354:ℝ)/2044604935904153045) * (d*t) + ((879027576405456951:ℝ)/2044604935904153045) * (d*t^2)) ^ 2 +
      d * ((435675874488156417347:ℝ)/1533453701928114783750) * ((1:ℝ) * (d*t) + ((-25905835652671407171:ℝ)/51255985233900754982) * (d*t^2)) ^ 2 +
      d * ((1111253083530274889621:ℝ)/192209944627127831182500) * ((1:ℝ) * (d*t^2)) ^ 2 +
      t * d * ((1217:ℝ)/500) * ((1:ℝ) * (1) + ((715:ℝ)/1217) * (t) + ((599:ℝ)/2434) * (t^2) + ((-527:ℝ)/1217) * (t^3) + ((23:ℝ)/2434) * (d) + ((38:ℝ)/1217) * (d*t)) ^ 2 +
      t * d * ((938573:ℝ)/273825) * ((1:ℝ) * (t) + ((200529:ℝ)/3754292) * (t^2) + ((-5634027:ℝ)/18771460) * (t^3) + ((1300599:ℝ)/18771460) * (d) + ((-187983:ℝ)/9385730) * (d*t)) ^ 2 +
      t * d * ((8906382499:ℝ)/8447157000) * ((1:ℝ) * (t^2) + ((-9066572649:ℝ)/17812764998) * (t^3) + ((116636895:ℝ)/1272340357) * (d) + ((-828129762:ℝ)/8906382499) * (d*t)) ^ 2 +
      t * d * ((18328104621713:ℝ)/1603148849820000) * ((1:ℝ) * (t^3) + ((240188144868:ℝ)/220820537611) * (d) + ((-89125717575096:ℝ)/18328104621713) * (d*t)) ^ 2 +
      t * d * ((5265926286997:ℝ)/11041026880550) * ((1:ℝ) * (d) + ((-57966344906273:ℝ)/105318525739940) * (d*t)) ^ 2 +
      t * d * ((387365507963483263:ℝ)/8741437636415020000) * ((1:ℝ) * (d*t)) ^ 2 := by
    unfold NA; ring
  rw [e]; positivity

/-- the multiplier value at `q = 0`, in the odds coordinate `u = x/(1-x)` -/
noncomputable def Gf (u : ℝ) : ℝ := (u - 1) / 24 + 25 * u * (u - 1) / (24 * (3 * (u - 1 / 6) ^ 2 + 35 / 12))

lemma polyA (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    (P ^ 2 * S ^ 2 / (1 + P ^ 2 * S ^ 2)) ^ 2 ≤ 1 / 4 + Gf (P ^ 2) + Gf (S ^ 2) := by
  have h1 : 0 < 1 + P ^ 2 * S ^ 2 := by positivity
  have h2 : 0 < 3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12 := by positivity
  have h3 : 0 < 3 * (S ^ 2 - 1 / 6) ^ 2 + 35 / 12 := by positivity
  rw [← sub_nonneg]
  have key : 1 / 4 + Gf (P ^ 2) + Gf (S ^ 2) - (P ^ 2 * S ^ 2 / (1 + P ^ 2 * S ^ 2)) ^ 2
      = 9 * NA (P * S) ((P - S) ^ 2) / (4 * (3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12)
          * (3 * (S ^ 2 - 1 / 6) ^ 2 + 35 / 12) * (1 + P ^ 2 * S ^ 2) ^ 2) := by
    unfold Gf NA
    field_simp
    ring
  rw [key]
  have := sosA (P * S) ((P - S) ^ 2) (by positivity) (by positivity)
  positivity

lemma polyB (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    (1 / (1 + P ^ 2 * S ^ 2)) ^ 2 ≤ 1 / 4 + Gf ((1 / P) ^ 2) + Gf ((1 / S) ^ 2) := by
  have h := polyA (1 / P) (1 / S) (by positivity) (by positivity)
  have e : (1 / P) ^ 2 * (1 / S) ^ 2 / (1 + (1 / P) ^ 2 * (1 / S) ^ 2) = 1 / (1 + P ^ 2 * S ^ 2) := by
    field_simp; ring
  rwa [e] at h

/-- odds coordinate of an interior report -/
lemma odds {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ P : ℝ, 0 < P ∧ (1 - x) / x = 1 / P ^ 2 ∧
      Gf (P ^ 2) = (B x 0 - 2) / 24 - x * phi x ∧
      Gf ((1 / P) ^ 2) = (B x 1 - 2) / 24 + (1 - x) * phi x := by
  have hq : 0 < x / (1 - x) := div_pos h0 (by linarith)
  refine ⟨Real.sqrt (x / (1 - x)), Real.sqrt_pos.2 hq, ?_⟩
  have hP2 : Real.sqrt (x / (1 - x)) ^ 2 = x / (1 - x) := Real.sq_sqrt hq.le
  have hPpos : 0 < Real.sqrt (x / (1 - x)) := Real.sqrt_pos.2 hq
  set P := Real.sqrt (x / (1 - x))
  have n1 : 1 - x ≠ 0 := by linarith
  have n0 : x ≠ 0 := h0.ne'
  have hx : x = P ^ 2 / (1 + P ^ 2) := by
    rw [hP2]; field_simp; ring
  have hD : 0 < 3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12 := by positivity
  have hE : 0 < 168 * (x - 1 / 2) ^ 2 + 30 := phi_den
  refine ⟨?_, ?_, ?_⟩
  · rw [hP2]; field_simp
  · rw [hx] at hE ⊢; unfold Gf B phi; field_simp; ring
  · rw [hx] at hE ⊢; unfold Gf B phi; field_simp; ring

/-- the pointwise certificate, on the almost-sure set where boundary reports are correct. -/
lemma pt {x₁ x₂ q : ℝ} (hx₁ : x₁ ∈ Icc (0:ℝ) 1) (hx₂ : x₂ ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (a₁ : x₁ = 0 → q = 0) (b₁ : x₁ = 1 → q = 1) (a₂ : x₂ = 0 → q = 0) (b₂ : x₂ = 1 → q = 1) :
    (fAlpha 1 x₁ x₂ - q) ^ 2 ≤ 1 / 4 + (B x₁ q - 2) / 24 + (B x₂ q - 2) / 24
      + phi x₁ * (q - x₁) + phi x₂ * (q - x₂) := by
  have pl1 := @phi_mul_le x₁; have pl2 := @phi_mul_le x₂
  have pg1 := @phi_mul_ge x₁; have pg2 := @phi_mul_ge x₂
  obtain ⟨l1, u1⟩ := hx₁; obtain ⟨l2, u2⟩ := hx₂; obtain ⟨lq, uq⟩ := hq
  unfold fAlpha
  split_ifs with hc hz ho
  · exfalso
    rcases hc with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have := a₁ (le_antisymm h1' l1); have := b₂ (le_antisymm u2 h2'); linarith
    · have := b₁ (le_antisymm u1 h1'); have := a₂ (le_antisymm h2' l2); linarith
  · push Not at hc
    rcases hz with h' | h'
    · have e1 : x₁ = 0 := le_antisymm h' l1
      have hq0 := a₁ e1
      have hx2 : x₂ < 1 := lt_of_le_of_ne u2 (fun h => by have := b₂ h; linarith)
      subst e1 hq0
      have : 1 ≤ 1 / (1 - x₂) := by rw [le_div_iff₀ (by linarith)]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith
    · have e2 : x₂ = 0 := le_antisymm h' l2
      have hq0 := a₂ e2
      have hx1 : x₁ < 1 := lt_of_le_of_ne u1 (fun h => by have := b₁ h; linarith)
      subst e2 hq0
      have : 1 ≤ 1 / (1 - x₁) := by rw [le_div_iff₀ (by linarith)]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith
  · push Not at hc hz
    rcases ho with h' | h'
    · have e1 : x₁ = 1 := le_antisymm u1 h'
      have hq1 := b₁ e1
      subst e1 hq1
      have : 1 ≤ 1 / x₂ := by rw [le_div_iff₀ hz.2]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith
    · have e2 : x₂ = 1 := le_antisymm u2 h'
      have hq1 := b₂ e2
      subst e2 hq1
      have : 1 ≤ 1 / x₁ := by rw [le_div_iff₀ hz.1]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith
  · push Not at hc hz ho
    obtain ⟨P, hP, eP, gP0, gP1⟩ := odds hz.1 ho.1
    obtain ⟨S, hS, eS, gS0, gS1⟩ := odds hz.2 ho.2
    rw [Real.rpow_one, Real.rpow_one, eP, eS]
    have e : 1 / (1 + 1 / P ^ 2 * (1 / S ^ 2)) = P ^ 2 * S ^ 2 / (1 + P ^ 2 * S ^ 2) := by
      field_simp; try ring
    have e' : 1 - P ^ 2 * S ^ 2 / (1 + P ^ 2 * S ^ 2) = 1 / (1 + P ^ 2 * S ^ 2) := by
      field_simp; ring
    rw [e]
    have A0 := polyA P S hP hS
    have A1 := polyB P S hP hS
    rw [gP0, gS0] at A0
    rw [gP1, gS1, ← e'] at A1
    have hB1 : B x₁ q = q * B x₁ 1 + (1 - q) * B x₁ 0 := by unfold B; ring
    have hB2 : B x₂ q = q * B x₂ 1 + (1 - q) * B x₂ 0 := by unfold B; ring
    rw [hB1, hB2]
    set f := P ^ 2 * S ^ 2 / (1 + P ^ 2 * S ^ 2)
    have conv : (f - q) ^ 2 = (1 - q) * f ^ 2 + q * (1 - f) ^ 2 - q * (1 - q) := by ring
    rw [conv]
    nlinarith [mul_le_mul_of_nonneg_left A0 (sub_nonneg.2 uq), mul_le_mul_of_nonneg_left A1 lq,
      mul_nonneg lq (sub_nonneg.2 uq)]

lemma integrable_of_bdd (I : Instance.{u}) {g : Bool × I.S₁ × I.S₂ → ℝ}
    (hg : AEStronglyMeasurable g I.law) (hb : ∀ᵐ p ∂I.law, ‖g p‖ ≤ 1) : Integrable g I.law :=
  Integrable.of_bound hg 1 hb

/-- `E[φ(x_i)(q - x_i)] = 0`, and the term is integrable. -/
lemma int_phi (I : Instance.{u}) (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ I.sigma₁₂) :
    Integrable (fun p => phi (condExp m I.law I.theta p) * (I.bayes p - condExp m I.law I.theta p))
      I.law ∧
    ∫ p, phi (condExp m I.law I.theta p) * (I.bayes p - condExp m I.law I.theta p) ∂I.law = 0 := by
  have hm0 : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    hm.trans I.sigma₁₂_le
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  set r := condExp m I.law I.theta with hr
  have hrm : ∀ᵐ p ∂I.law, r p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem m hm0
  have hbm : ∀ᵐ p ∂I.law, I.bayes p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  have rsm' : StronglyMeasurable[m] r := stronglyMeasurable_condExp
  have hsm : StronglyMeasurable[m] (fun p => phi (r p)) :=
    (measurable_phi.comp rsm'.measurable).stronglyMeasurable
  have hsm12 : StronglyMeasurable[I.sigma₁₂] (fun p => phi (r p)) := hsm.mono hm
  have hb : ∀ᵐ p ∂I.law, ‖phi (r p)‖ ≤ 1 := by
    filter_upwards [hrm] with p hp
    rw [Real.norm_eq_abs]; exact phi_abs hp
  have hae : AEStronglyMeasurable (fun p => phi (r p)) I.law := (hsm.mono hm0).aestronglyMeasurable
  have rae : AEStronglyMeasurable r I.law := (rsm'.mono hm0).aestronglyMeasurable
  have bae : AEStronglyMeasurable I.bayes I.law :=
    (stronglyMeasurable_condExp.mono I.sigma₁₂_le).aestronglyMeasurable
  have i1 : Integrable (fun p => phi (r p) * I.bayes p) I.law := by
    refine integrable_of_bdd I (hae.mul bae) ?_
    filter_upwards [hb, hbm] with p h1 h2
    rw [norm_mul]
    have : ‖I.bayes p‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h2.1, h2.2]
    nlinarith [norm_nonneg (phi (r p)), norm_nonneg (I.bayes p)]
  have i2 : Integrable (fun p => phi (r p) * r p) I.law := by
    refine integrable_of_bdd I (hae.mul rae) ?_
    filter_upwards [hb, hrm] with p h1 h2
    rw [norm_mul]
    have : ‖r p‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h2.1, h2.2]
    nlinarith [norm_nonneg (phi (r p)), norm_nonneg (r p)]
  have e1 : ∫ p, phi (r p) * I.bayes p ∂I.law = ∫ p, phi (r p) * I.theta p ∂I.law :=
    I.int_mul_condExp' _ I.sigma₁₂_le _ hsm12 hb
  have e2 : ∫ p, phi (r p) * r p ∂I.law = ∫ p, phi (r p) * I.theta p ∂I.law :=
    I.int_mul_condExp' m hm0 _ hsm hb
  have : (fun p => phi (r p) * (I.bayes p - r p))
      = fun p => phi (r p) * I.bayes p - phi (r p) * r p := by funext p; ring
  rw [this]
  exact ⟨i1.sub i2, by rw [integral_sub i1 i2, e1, e2, sub_self]⟩

/-- On every information structure, naive Bayes `f_1` has regret at most `1/4`. -/
lemma regret_le (I : Instance.{u}) : regret (fAlpha 1) I ≤ 1 / 4 := by
  obtain ⟨hagg, hmeas, -⟩ := fAlpha_admissible.{u} 1
  rw [lemma_2_1 _ hagg hmeas I]
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  obtain ⟨Bi1, BI1, Z1, O1⟩ := expert I I.sigma₁ I.sigma₁_le_sigma₁₂
  obtain ⟨Bi2, BI2, Z2, O2⟩ := expert I I.sigma₂ I.sigma₂_le_sigma₁₂
  obtain ⟨Pi1, PI1⟩ := int_phi I I.sigma₁ I.sigma₁_le_sigma₁₂
  obtain ⟨Pi2, PI2⟩ := int_phi I I.sigma₂ I.sigma₂_le_sigma₁₂
  have m1 : ∀ᵐ p ∂I.law, I.report₁ p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁_le
  have m2 : ∀ᵐ p ∂I.law, I.report₂ p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₂_le
  have mb : ∀ᵐ p ∂I.law, I.bayes p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  have Bi1' : Integrable (fun p => B (I.report₁ p) (I.bayes p)) I.law := Bi1
  have Bi2' : Integrable (fun p => B (I.report₂ p) (I.bayes p)) I.law := Bi2
  have Pi1' : Integrable (fun p => phi (I.report₁ p) * (I.bayes p - I.report₁ p)) I.law := Pi1
  have Pi2' : Integrable (fun p => phi (I.report₂ p) * (I.bayes p - I.report₂ p)) I.law := Pi2
  have PI1' : ∫ p, phi (I.report₁ p) * (I.bayes p - I.report₁ p) ∂I.law = 0 := PI1
  have PI2' : ∫ p, phi (I.report₂ p) * (I.bayes p - I.report₂ p) ∂I.law = 0 := PI2
  have BI1' : ∫ p, B (I.report₁ p) (I.bayes p) ∂I.law ≤ 2 := BI1
  have BI2' : ∫ p, B (I.report₂ p) (I.bayes p) ∂I.law ≤ 2 := BI2
  have iB : Integrable (fun p => 1 / 24 * (B (I.report₁ p) (I.bayes p)
      + B (I.report₂ p) (I.bayes p))) I.law := (Bi1'.add Bi2').const_mul _
  have iZ : Integrable (fun p => phi (I.report₁ p) * (I.bayes p - I.report₁ p)
      + phi (I.report₂ p) * (I.bayes p - I.report₂ p)) I.law := Pi1'.add Pi2'
  have J : Integrable (fun p => (1 / 4 - 1 / 6 : ℝ) + (1 / 24 * (B (I.report₁ p) (I.bayes p)
      + B (I.report₂ p) (I.bayes p)) + (phi (I.report₁ p) * (I.bayes p - I.report₁ p)
      + phi (I.report₂ p) * (I.bayes p - I.report₂ p)))) I.law :=
    (integrable_const _).add (iB.add iZ)
  have key2 : ∫ p, (fAlpha 1 (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law
      ≤ ∫ p, ((1 / 4 - 1 / 6 : ℝ) + (1 / 24 * (B (I.report₁ p) (I.bayes p)
      + B (I.report₂ p) (I.bayes p)) + (phi (I.report₁ p) * (I.bayes p - I.report₁ p)
      + phi (I.report₂ p) * (I.bayes p - I.report₂ p)))) ∂I.law := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) J ?_
    filter_upwards [m1, m2, mb, Z1, O1, Z2, O2] with p y1 y2 y3 z1 o1 z2 o2
    have := pt y1 y2 y3 z1 o1 z2 o2
    linarith
  have s1 := integral_add (integrable_const (1 / 4 - 1 / 6 : ℝ)) (iB.add iZ)
  have s2 := integral_add iB iZ
  have s3 : ∫ p, 1 / 24 * (B (I.report₁ p) (I.bayes p) + B (I.report₂ p) (I.bayes p)) ∂I.law
      = 1 / 24 * ∫ p, (B (I.report₁ p) (I.bayes p) + B (I.report₂ p) (I.bayes p)) ∂I.law :=
    integral_const_mul _ _
  have s4 := integral_add Bi1' Bi2'
  have s5 := integral_add Pi1' Pi2'
  simp only [Pi.add_apply] at s1 s2 s4 s5
  rw [s1, s2, s3, s4, s5, PI1', PI2', integral_const] at key2
  simp at key2
  linarith

end One

/-- Naive Bayes aggregation `f_1` (Definition 3.1 with `α = 1`, `logit f = logit x₁ + logit x₂`)
has worst-case regret exactly `1/4` over all information structures, the minimax value of
Corollary 4.2. -/
theorem RegGen_fAlpha_one_eq_aux : RegGen.{u} (fAlpha 1) = ((1 / 4 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun I _ => EReal.coe_le_coe_iff.2 (One.regret_le I)
  · rw [← corollary_4_2.{u}.1]
    exact iInf_le (fun f : {f : ℝ → ℝ → ℝ // IsAggFn f} => RegGen.{u} f.1)
      ⟨_, (fAlpha_admissible.{u} 1).1⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution : RegGen.{u} (fAlpha 1) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_fAlpha_one_eq_aux
