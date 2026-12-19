-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_kong_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:17:37.506235+00:00
-- url     : https://prove2.me/submissions/b39a65aa-81c1-4d70-bd9e-d9cb468f3bde

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1
import Theorems.hex_0b.hex_e3.Thm_PriorAgnosticAgg_corollary_4_2
import Theorems.hex_96.hex_61.Thm_PriorAgnosticAgg_fAlpha_admissible
import Theorems.hex_94.hex_03.Thm_PriorAgnosticAgg_kong_core_ineq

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



namespace KongG
open Set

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

/-- the multiplier value at `q = 0`, in the odds coordinate `u = x/(1-x)` -/
noncomputable def Gf (u : ℝ) : ℝ := (u - 1) / 24 + 25 * u * (u - 1) / (24 * (3 * (u - 1 / 6) ^ 2 + 35 / 12))

/-- the bounded multiplier of the `α = 1/2` certificate -/
noncomputable def gh (x : ℝ) : ℝ := (1 - 2 * x) / (1 + 4 * x - 4 * x ^ 2)

lemma gh_den {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < 1 + 4 * x - 4 * x ^ 2 := by
  nlinarith [hx.1, hx.2]

lemma gh_mul_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : gh x * x ≤ 1 / 4 := by
  have hd := gh_den hx
  unfold gh; rw [div_mul_eq_mul_div, div_le_iff₀ hd]; nlinarith [hx.1, hx.2]

lemma gh_mul_ge {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : -(1 / 4) ≤ gh x * (1 - x) := by
  have hd := gh_den hx
  unfold gh; rw [div_mul_eq_mul_div, le_div_iff₀ hd]; nlinarith [hx.1, hx.2]

lemma gh_abs {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |gh x| ≤ 1 := by
  have hd := gh_den hx
  unfold gh; rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  constructor <;> nlinarith [hx.1, hx.2]

lemma measurable_gh : Measurable gh := by
  unfold gh; fun_prop

/-- the `q = 0` value of the `α = 1/2` multiplier in the odds coordinate -/
noncomputable def Gh (u : ℝ) : ℝ := u * (u - 1) / (u ^ 2 + 6 * u + 1)

/-- odds coordinate of an interior report -/
lemma odds {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ P : ℝ, 0 < P ∧ (1 - x) / x = 1 / P ^ 2 ∧
      Gf (P ^ 2) = (B x 0 - 2) / 24 - x * phi x ∧
      Gf ((1 / P) ^ 2) = (B x 1 - 2) / 24 + (1 - x) * phi x ∧
      Gh (P ^ 2) = -(x * gh x) ∧ Gh ((1 / P) ^ 2) = (1 - x) * gh x := by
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
  have eg : 1 + 4 * x - 4 * x ^ 2 = ((P ^ 2) ^ 2 + 6 * P ^ 2 + 1) / (1 + P ^ 2) ^ 2 := by
    rw [hx]; field_simp; ring
  have hG : 0 < (P ^ 2) ^ 2 + 6 * P ^ 2 + 1 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hP2]; field_simp
  · rw [hx] at hE ⊢; unfold Gf B phi; field_simp; ring
  · rw [hx] at hE ⊢; unfold Gf B phi; field_simp; ring
  · unfold gh; rw [eg, hx]; unfold Gh; field_simp; ring
  · unfold gh; rw [eg, hx]; unfold Gh; field_simp; ring


/-- the Kong et al. formula with exponent `b` (`b = 2λ̂ - 1`) -/
noncomputable def kongF (b x₁ x₂ : ℝ) : ℝ :=
  (1 - (x₁ + x₂) / 2) ^ b * x₁ * x₂ /
    ((1 - (x₁ + x₂) / 2) ^ b * x₁ * x₂ + ((x₁ + x₂) / 2) ^ b * (1 - x₁) * (1 - x₂))

/-- the Kong et al. aggregator with the boundary convention `f(1,1) = 1` -/
noncomputable def kongf (l x₁ x₂ : ℝ) : ℝ :=
  if x₁ = 1 ∧ x₂ = 1 then 1 else kongF (2 * l - 1) x₁ x₂

lemma kongF_nonneg {b x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (0:ℝ) 1) (hx₂ : x₂ ∈ Icc (0:ℝ) 1) :
    0 ≤ kongF b x₁ x₂ ∧ kongF b x₁ x₂ ≤ 1 := by
  obtain ⟨l1, u1⟩ := hx₁; obtain ⟨l2, u2⟩ := hx₂
  unfold kongF
  have hA : 0 ≤ (1 - (x₁ + x₂) / 2) ^ b * x₁ * x₂ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) l1) l2
  have hB : 0 ≤ ((x₁ + x₂) / 2) ^ b * (1 - x₁) * (1 - x₂) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)) (by linarith)
  exact ⟨div_nonneg hA (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

lemma kongf_zero_left {l x₂ : ℝ} : kongf l 0 x₂ = 0 := by
  unfold kongf kongF; simp

lemma kongf_zero_right {l x₁ : ℝ} : kongf l x₁ 0 = 0 := by
  unfold kongf kongF; simp

lemma kongf_one_left {l x₂ : ℝ} (h0 : 0 < x₂) (h1 : x₂ ≤ 1) : kongf l 1 x₂ = 1 := by
  unfold kongf
  by_cases h : x₂ = 1
  · simp [h]
  · have hlt : x₂ < 1 := lt_of_le_of_ne h1 h
    rw [if_neg (by tauto)]
    unfold kongF
    have : 0 < (1 - (1 + x₂) / 2) ^ (2 * l - 1) := Real.rpow_pos_of_pos (by linarith) _
    have hn : 0 < (1 - (1 + x₂) / 2) ^ (2 * l - 1) * 1 * x₂ := by positivity
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    exact div_self hn.ne'

lemma kongf_one_right {l x₁ : ℝ} (h0 : 0 < x₁) (h1 : x₁ ≤ 1) : kongf l x₁ 1 = 1 := by
  unfold kongf
  by_cases h : x₁ = 1
  · simp [h]
  · have hlt : x₁ < 1 := lt_of_le_of_ne h1 h
    rw [if_neg (by tauto)]
    unfold kongF
    have : 0 < (1 - (x₁ + 1) / 2) ^ (2 * l - 1) := Real.rpow_pos_of_pos (by linarith) _
    have hn : 0 < (1 - (x₁ + 1) / 2) ^ (2 * l - 1) * x₁ * 1 := by positivity
    simp only [sub_self, mul_zero, add_zero]
    exact div_self hn.ne'

/-- the complement symmetry of the Kong formula on interior reports -/
lemma kongF_compl {b x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₁' : x₁ < 1) (h₂ : 0 < x₂) (h₂' : x₂ < 1) :
    kongF b (1 - x₁) (1 - x₂) = 1 - kongF b x₁ x₂ := by
  unfold kongF
  have e1 : 1 - (1 - x₁ + (1 - x₂)) / 2 = (x₁ + x₂) / 2 := by ring
  have e2 : (1 - x₁ + (1 - x₂)) / 2 = 1 - (x₁ + x₂) / 2 := by ring
  rw [e1, e2, sub_sub_cancel, sub_sub_cancel]
  have ha : 0 < (1 - (x₁ + x₂) / 2) ^ b := Real.rpow_pos_of_pos (by linarith) _
  have hb : 0 < ((x₁ + x₂) / 2) ^ b := Real.rpow_pos_of_pos (by linarith) _
  have hd : 0 < (1 - (x₁ + x₂) / 2) ^ b * x₁ * x₂ + ((x₁ + x₂) / 2) ^ b * (1 - x₁) * (1 - x₂) := by
    have : 0 < (1 - x₁) * (1 - x₂) := mul_pos (by linarith) (by linarith)
    positivity
  generalize (1 - (x₁ + x₂) / 2) ^ b = A at ha hd ⊢
  generalize ((x₁ + x₂) / 2) ^ b = C at hb hd ⊢
  have e : C * (1 - x₁) * (1 - x₂) + A * x₁ * x₂ = A * x₁ * x₂ + C * (1 - x₁) * (1 - x₂) := by ring
  rw [e, eq_sub_iff_add_eq, ← add_div, add_comm (C * (1 - x₁) * (1 - x₂)), div_self hd.ne']

/-- the core `q = 0` inequality, from the platform lemma -/
lemma coreK {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    kongF b (P ^ 2 / (1 + P ^ 2)) (S ^ 2 / (1 + S ^ 2)) ^ 2
      ≤ b * (1 / 4 + Gh (P ^ 2) + Gh (S ^ 2)) + (1 - b) * (1 / 4 + Gf (P ^ 2) + Gf (S ^ 2)) :=
  kong_core_ineq b hb0 hb1 P S hP hS

/-- the pointwise certificate for the Kong family, `b = 2λ̂ - 1 ∈ [0,1]` -/
lemma pt {l : ℝ} (hb0 : 0 ≤ 2 * l - 1) (hb1 : 2 * l - 1 ≤ 1) {x₁ x₂ q : ℝ} (hx₁ : x₁ ∈ Icc (0:ℝ) 1)
    (hx₂ : x₂ ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (a₁ : x₁ = 0 → q = 0) (b₁ : x₁ = 1 → q = 1) (a₂ : x₂ = 0 → q = 0) (b₂ : x₂ = 1 → q = 1) :
    (kongf l x₁ x₂ - q) ^ 2 ≤ 1 / 4 + (2 * l - 1) * (gh x₁ * (q - x₁) + gh x₂ * (q - x₂))
      + (1 - (2 * l - 1)) * ((B x₁ q - 2) / 24 + (B x₂ q - 2) / 24
        + phi x₁ * (q - x₁) + phi x₂ * (q - x₂)) := by
  set b := 2 * l - 1 with hbdef
  have w1 : 0 ≤ b := hb0
  have w2 : 0 ≤ 1 - b := by linarith
  have pl1 := @phi_mul_le x₁; have pl2 := @phi_mul_le x₂
  have pg1 := @phi_mul_ge x₁; have pg2 := @phi_mul_ge x₂
  have gl1 := gh_mul_le hx₁; have gl2 := gh_mul_le hx₂
  have gg1 := gh_mul_ge hx₁; have gg2 := gh_mul_ge hx₂
  obtain ⟨l1, u1⟩ := hx₁; obtain ⟨l2, u2⟩ := hx₂; obtain ⟨lq, uq⟩ := hq
  by_cases hz : x₁ = 0 ∨ x₂ = 0
  · rcases hz with e1 | e2
    · have hq0 := a₁ e1
      have hx2 : x₂ < 1 := lt_of_le_of_ne u2 (fun h => by have := b₂ h; linarith)
      subst e1 hq0
      rw [kongf_zero_left]
      have : 1 ≤ 1 / (1 - x₂) := by rw [le_div_iff₀ (by linarith)]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith [mul_le_mul_of_nonneg_left gl2 w1, mul_le_mul_of_nonneg_left pl2 w2,
        mul_le_mul_of_nonneg_left this w2]
    · have hq0 := a₂ e2
      have hx1 : x₁ < 1 := lt_of_le_of_ne u1 (fun h => by have := b₁ h; linarith)
      subst e2 hq0
      rw [kongf_zero_right]
      have : 1 ≤ 1 / (1 - x₁) := by rw [le_div_iff₀ (by linarith)]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith [mul_le_mul_of_nonneg_left gl1 w1, mul_le_mul_of_nonneg_left pl1 w2,
        mul_le_mul_of_nonneg_left this w2]
  push Not at hz
  have hp1 : 0 < x₁ := lt_of_le_of_ne l1 (Ne.symm hz.1)
  have hp2 : 0 < x₂ := lt_of_le_of_ne l2 (Ne.symm hz.2)
  by_cases ho : x₁ = 1 ∨ x₂ = 1
  · rcases ho with e1 | e2
    · have hq1 := b₁ e1
      subst e1 hq1
      rw [kongf_one_left hp2 u2]
      have : 1 ≤ 1 / x₂ := by rw [le_div_iff₀ hp2]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith [mul_le_mul_of_nonneg_left gg2 w1, mul_le_mul_of_nonneg_left pg2 w2,
        mul_le_mul_of_nonneg_left this w2]
    · have hq1 := b₂ e2
      subst e2 hq1
      rw [kongf_one_right hp1 u1]
      have : 1 ≤ 1 / x₁ := by rw [le_div_iff₀ hp1]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith [mul_le_mul_of_nonneg_left gg1 w1, mul_le_mul_of_nonneg_left pg1 w2,
        mul_le_mul_of_nonneg_left this w2]
  push Not at ho
  have hl1 : x₁ < 1 := lt_of_le_of_ne u1 ho.1
  have hl2 : x₂ < 1 := lt_of_le_of_ne u2 ho.2
  have hk : kongf l x₁ x₂ = kongF b x₁ x₂ := by
    unfold kongf; rw [if_neg (by tauto)]
  rw [hk]
  obtain ⟨P, hP, eP, gP0, gP1, hP0, hP1⟩ := odds hp1 hl1
  obtain ⟨S, hS, eS, gS0, gS1, hS0, hS1⟩ := odds hp2 hl2
  have hxP : x₁ = P ^ 2 / (1 + P ^ 2) := by
    rw [eq_div_iff (by positivity)]
    field_simp at eP
    linarith
  have hxS : x₂ = S ^ 2 / (1 + S ^ 2) := by
    rw [eq_div_iff (by positivity)]
    field_simp at eS
    linarith
  have A0 := coreK w1 hb1 P S hP hS
  have A1 := coreK w1 hb1 (1 / P) (1 / S) (by positivity) (by positivity)
  have eP1 : (1 / P) ^ 2 / (1 + (1 / P) ^ 2) = 1 - x₁ := by rw [hxP]; field_simp; ring
  have eS1 : (1 / S) ^ 2 / (1 + (1 / S) ^ 2) = 1 - x₂ := by rw [hxS]; field_simp; ring
  rw [eP1, eS1, kongF_compl hp1 hl1 hp2 hl2] at A1
  rw [← hxP, ← hxS] at A0
  rw [gP0, gS0, hP0, hS0] at A0
  rw [gP1, gS1, hP1, hS1] at A1
  have hB1 : B x₁ q = q * B x₁ 1 + (1 - q) * B x₁ 0 := by unfold B; ring
  have hB2 : B x₂ q = q * B x₂ 1 + (1 - q) * B x₂ 0 := by unfold B; ring
  rw [hB1, hB2]
  set f := kongF b x₁ x₂
  have conv : (f - q) ^ 2 = (1 - q) * f ^ 2 + q * (1 - f) ^ 2 - q * (1 - q) := by ring
  rw [conv]
  linarith [mul_le_mul_of_nonneg_left A0 (sub_nonneg.2 uq), mul_le_mul_of_nonneg_left A1 lq,
    mul_nonneg lq (sub_nonneg.2 uq)]


lemma kongf_agg (l : ℝ) : IsAggFn (kongf l) := by
  intro x₁ hx₁ x₂ hx₂
  unfold kongf
  split_ifs
  · norm_num
  · exact kongF_nonneg hx₁ hx₂

lemma kongf_meas (l : ℝ) : Measurable (Function.uncurry (kongf l)) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 = 1 ∧ p.2 = 1} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  show Measurable (fun p : ℝ × ℝ => kongf l p.1 p.2)
  unfold kongf kongF
  exact Measurable.ite hs measurable_const (by fun_prop)

lemma integrable_of_bdd (I : Instance.{u}) {g : Bool × I.S₁ × I.S₂ → ℝ}
    (hg : AEStronglyMeasurable g I.law) (hb : ∀ᵐ p ∂I.law, ‖g p‖ ≤ 1) : Integrable g I.law :=
  Integrable.of_bound hg 1 hb

/-- `E[m(x_i)(q - x_i)] = 0` for a bounded measurable multiplier `m`, and the term is integrable. -/
lemma int_mult (I : Instance.{u}) (mf : ℝ → ℝ) (hmf : Measurable mf)
    (hmb : ∀ x ∈ Icc (0:ℝ) 1, |mf x| ≤ 1) (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ I.sigma₁₂) :
    Integrable (fun p => mf (condExp m I.law I.theta p) * (I.bayes p - condExp m I.law I.theta p))
      I.law ∧
    ∫ p, mf (condExp m I.law I.theta p) * (I.bayes p - condExp m I.law I.theta p) ∂I.law = 0 := by
  have hm0 : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    hm.trans I.sigma₁₂_le
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  set r := condExp m I.law I.theta with hr
  have hrm : ∀ᵐ p ∂I.law, r p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem m hm0
  have hbm : ∀ᵐ p ∂I.law, I.bayes p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  have rsm' : StronglyMeasurable[m] r := stronglyMeasurable_condExp
  have hsm : StronglyMeasurable[m] (fun p => mf (r p)) :=
    (hmf.comp rsm'.measurable).stronglyMeasurable
  have hsm12 : StronglyMeasurable[I.sigma₁₂] (fun p => mf (r p)) := hsm.mono hm
  have hb : ∀ᵐ p ∂I.law, ‖mf (r p)‖ ≤ 1 := by
    filter_upwards [hrm] with p hp
    rw [Real.norm_eq_abs]; exact hmb _ hp
  have hae : AEStronglyMeasurable (fun p => mf (r p)) I.law := (hsm.mono hm0).aestronglyMeasurable
  have rae : AEStronglyMeasurable r I.law := (rsm'.mono hm0).aestronglyMeasurable
  have bae : AEStronglyMeasurable I.bayes I.law :=
    (stronglyMeasurable_condExp.mono I.sigma₁₂_le).aestronglyMeasurable
  have i1 : Integrable (fun p => mf (r p) * I.bayes p) I.law := by
    refine integrable_of_bdd I (hae.mul bae) ?_
    filter_upwards [hb, hbm] with p h1 h2
    rw [norm_mul]
    have : ‖I.bayes p‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h2.1, h2.2]
    nlinarith [norm_nonneg (mf (r p)), norm_nonneg (I.bayes p)]
  have i2 : Integrable (fun p => mf (r p) * r p) I.law := by
    refine integrable_of_bdd I (hae.mul rae) ?_
    filter_upwards [hb, hrm] with p h1 h2
    rw [norm_mul]
    have : ‖r p‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h2.1, h2.2]
    nlinarith [norm_nonneg (mf (r p)), norm_nonneg (r p)]
  have e1 : ∫ p, mf (r p) * I.bayes p ∂I.law = ∫ p, mf (r p) * I.theta p ∂I.law :=
    I.int_mul_condExp' _ I.sigma₁₂_le _ hsm12 hb
  have e2 : ∫ p, mf (r p) * r p ∂I.law = ∫ p, mf (r p) * I.theta p ∂I.law :=
    I.int_mul_condExp' m hm0 _ hsm hb
  have : (fun p => mf (r p) * (I.bayes p - r p))
      = fun p => mf (r p) * I.bayes p - mf (r p) * r p := by funext p; ring
  rw [this]
  exact ⟨i1.sub i2, by rw [integral_sub i1 i2, e1, e2, sub_self]⟩

/-- On every information structure, the Kong aggregator with `λ̂ ∈ [1/2,1]` has regret at most `1/4`. -/
lemma regret_le (I : Instance.{u}) {l : ℝ} (hb0 : 0 ≤ 2 * l - 1) (hb1 : 2 * l - 1 ≤ 1) :
    regret (kongf l) I ≤ 1 / 4 := by
  rw [lemma_2_1 _ (kongf_agg l) (kongf_meas l) I]
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  have w1 : 0 ≤ 2 * l - 1 := hb0
  have w2 : 0 ≤ 1 - (2 * l - 1) := by linarith
  obtain ⟨Bi1, BI1, Z1, O1⟩ := expert I I.sigma₁ I.sigma₁_le_sigma₁₂
  obtain ⟨Bi2, BI2, Z2, O2⟩ := expert I I.sigma₂ I.sigma₂_le_sigma₁₂
  have phb : ∀ x ∈ Icc (0:ℝ) 1, |phi x| ≤ 1 := fun x hx => phi_abs hx
  have ghb : ∀ x ∈ Icc (0:ℝ) 1, |gh x| ≤ 1 := fun x hx => gh_abs hx
  obtain ⟨Pi1, PI1⟩ := int_mult I phi measurable_phi phb I.sigma₁ I.sigma₁_le_sigma₁₂
  obtain ⟨Pi2, PI2⟩ := int_mult I phi measurable_phi phb I.sigma₂ I.sigma₂_le_sigma₁₂
  obtain ⟨Hi1, HI1⟩ := int_mult I gh measurable_gh ghb I.sigma₁ I.sigma₁_le_sigma₁₂
  obtain ⟨Hi2, HI2⟩ := int_mult I gh measurable_gh ghb I.sigma₂ I.sigma₂_le_sigma₁₂
  have m1 : ∀ᵐ p ∂I.law, I.report₁ p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁_le
  have m2 : ∀ᵐ p ∂I.law, I.report₂ p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₂_le
  have mb : ∀ᵐ p ∂I.law, I.bayes p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  set B1 := fun p => B (I.report₁ p) (I.bayes p)
  set B2 := fun p => B (I.report₂ p) (I.bayes p)
  set Z1f := fun p => phi (I.report₁ p) * (I.bayes p - I.report₁ p)
  set Z2f := fun p => phi (I.report₂ p) * (I.bayes p - I.report₂ p)
  set H1f := fun p => gh (I.report₁ p) * (I.bayes p - I.report₁ p)
  set H2f := fun p => gh (I.report₂ p) * (I.bayes p - I.report₂ p)
  have Bi1' : Integrable B1 I.law := Bi1
  have Bi2' : Integrable B2 I.law := Bi2
  have Pi1' : Integrable Z1f I.law := Pi1
  have Pi2' : Integrable Z2f I.law := Pi2
  have Hi1' : Integrable H1f I.law := Hi1
  have Hi2' : Integrable H2f I.law := Hi2
  have PI1' : ∫ p, Z1f p ∂I.law = 0 := PI1
  have PI2' : ∫ p, Z2f p ∂I.law = 0 := PI2
  have HI1' : ∫ p, H1f p ∂I.law = 0 := HI1
  have HI2' : ∫ p, H2f p ∂I.law = 0 := HI2
  have BI1' : ∫ p, B1 p ∂I.law ≤ 2 := BI1
  have BI2' : ∫ p, B2 p ∂I.law ≤ 2 := BI2
  have iB : Integrable (fun p => (1 - (2 * l - 1)) / 24 * (B1 p + B2 p)) I.law :=
    (Bi1'.add Bi2').const_mul _
  have iH : Integrable (fun p => (2 * l - 1) * (H1f p + H2f p)) I.law := (Hi1'.add Hi2').const_mul _
  have iZ : Integrable (fun p => (1 - (2 * l - 1)) * (Z1f p + Z2f p)) I.law := (Pi1'.add Pi2').const_mul _
  have iHZ := iH.add iZ
  have iBHZ := iB.add iHZ
  have J := (integrable_const (1 / 4 - (1 - (2 * l - 1)) / 6 : ℝ)).add iBHZ
  have key2 : ∫ p, (kongf l (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law
      ≤ ∫ p, ((1 / 4 - (1 - (2 * l - 1)) / 6 : ℝ) + ((1 - (2 * l - 1)) / 24 * (B1 p + B2 p)
        + ((2 * l - 1) * (H1f p + H2f p) + (1 - (2 * l - 1)) * (Z1f p + Z2f p)))) ∂I.law := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) J ?_
    filter_upwards [m1, m2, mb, Z1, O1, Z2, O2] with p y1 y2 y3 z1 o1 z2 o2
    have := pt hb0 hb1 y1 y2 y3 z1 o1 z2 o2
    simp only [B1, B2, Z1f, Z2f, H1f, H2f]
    linarith
  have s1 := integral_add (integrable_const (1 / 4 - (1 - (2 * l - 1)) / 6 : ℝ)) iBHZ
  have s2 := integral_add iB iHZ
  have s3 := integral_add iH iZ
  have s4 : ∫ p, (1 - (2 * l - 1)) / 24 * (B1 p + B2 p) ∂I.law
      = (1 - (2 * l - 1)) / 24 * ∫ p, (B1 p + B2 p) ∂I.law := integral_const_mul _ _
  have s5 : ∫ p, (2 * l - 1) * (H1f p + H2f p) ∂I.law
      = (2 * l - 1) * ∫ p, (H1f p + H2f p) ∂I.law := integral_const_mul _ _
  have s6 : ∫ p, (1 - (2 * l - 1)) * (Z1f p + Z2f p) ∂I.law
      = (1 - (2 * l - 1)) * ∫ p, (Z1f p + Z2f p) ∂I.law := integral_const_mul _ _
  have s7 := integral_add Bi1' Bi2'
  have s8 := integral_add Hi1' Hi2'
  have s9 := integral_add Pi1' Pi2'
  simp only [Pi.add_apply] at s1 s2 s3 s7 s8 s9
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, PI1', PI2', HI1', HI2', integral_const] at key2
  simp at key2
  nlinarith


end KongG

/-- Kong et al.'s aggregator with parameter `λ̂ ∈ [1/2, 1]` (prior estimate `(x₁+x₂)/2`, with the convention
`f(1,1) = 1`) has worst-case regret exactly `1/4` over all information structures. -/
theorem RegGen_kong_eq_aux (l : ℝ) (hl : l ∈ Set.Icc (1 / 2 : ℝ) 1) :
    RegGen.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
      (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ + ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      = ((1 / 4 : ℝ) : EReal) := by
  change RegGen.{u} (KongG.kongf l) = _
  have hb0 : 0 ≤ 2 * l - 1 := by linarith [hl.1]
  have hb1 : 2 * l - 1 ≤ 1 := by linarith [hl.2]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun I _ => EReal.coe_le_coe_iff.2 (KongG.regret_le I hb0 hb1)
  · rw [← corollary_4_2.{u}.1]
    exact iInf_le (fun f : {f : ℝ → ℝ → ℝ // IsAggFn f} => RegGen.{u} f.1)
      ⟨_, KongG.kongf_agg l⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (l : ℝ) (hl : l ∈ Set.Icc (1 / 2 : ℝ) 1) :
    RegGen.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
      (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ + ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      = ((1 / 4 : ℝ) : EReal) :=
  RegGen_kong_eq_aux l hl
